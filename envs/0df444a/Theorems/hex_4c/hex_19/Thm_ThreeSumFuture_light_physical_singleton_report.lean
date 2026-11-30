-- Prove2me | Theorems.hex_4c.hex_19.Thm_ThreeSumFuture_light_physical_singleton_report
-- name    : ThreeSumFuture.light_physical_singleton_report
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T08:01:43.250953+00:00
-- url     : https://prove2.me/theorems/4c190319-0273-58f2-9ba5-5c98ebeb8c01
-- title:
--   A linear-time Light procedure writes a complete 3SUM certificate from target membership counts
-- statement:
--   For any address of the four-cell Light store procedure, there is one finite statement that can be installed at any entry of an enclosing program. It takes two readable integer arrays of length m and an output address. The first array lists the targets. The second gives nonnegative integers, positive exactly at the targets represented as a sum of one element from each operand. The two input regions may independently lie before or after the writable region. Assuming the specified intermediate products, running sums and addresses fit the machine bounds, the procedure writes the complete cap-one grouped 3SUM report with zero exceptional owners, returns its verdict, and preserves all memory outside the 1+4m output cells. It takes at most 300m+150 steps. Empty lists and repeated target values are included.
-- source:
--   Original postprocessing construction for the open uniform grouped 3SUM frontend at https://prove2.me/theorems/f98029a3-e8e7-5572-8594-9afb4763886b. The certificate semantics are established by https://prove2.me/theorems/85b716d1-867b-581f-9705-80754517d350. The argument-table primitive and Light execution rules come from Wang-jiong-han's implementation and the Anthropic Light formalization. See https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/ThreeSum/LightArgumentTable.lean.

import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Light ThreeSum ThreeSumFuture.GroupedMomentReport
open scoped BigOperators

theorem ThreeSumFuture.light_physical_singleton_report (write : ℕ) : ∃ stmt : Stmt,
    ∀ {P : Program} {entry depth ta ca dst : ℕ} {lim : Limits},
    P[entry]?=some stmt → P[write]?=some (LightArgumentTable.stores 0 4) →
    ∀ (left right targets : List ℤ) (initial : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ),
    (∀ i : Fin targets.length, z i=targets.get i) →
    (∀ i : Fin targets.length, 0<c i ↔ pairHit left right (targets.get i)) →
    (lim.space:ℤ)≤lim.word → depth<lim.depth → (4:ℤ)≤lim.word →
    (ta+targets.length≤dst ∨ dst+1+4*targets.length≤ta) →
    (ca+targets.length≤dst ∨ dst+1+4*targets.length≤ca) →
    ta+targets.length≤lim.space → ca+targets.length≤lim.space →
    dst+1+4*targets.length≤lim.space →
    (∀ j<targets.length, initial (ta+j)=z j) →
    (∀ j<targets.length, initial (ca+j)=(c j:ℤ)) →
    (∀ j<targets.length, |z j|≤lim.word) →
    (∀ j<targets.length, (c j:ℤ)≤lim.word) →
    (∀ j<targets.length, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word) →
    (∀ j≤targets.length, ((∑ i ∈ Finset.range j, c i : ℕ):ℤ)≤lim.word) →
    Meets lim P entry depth [ta,ca,targets.length,dst] initial (300*targets.length+150)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        SameOutside initial out dst (1+4*targets.length)) := by sorry
