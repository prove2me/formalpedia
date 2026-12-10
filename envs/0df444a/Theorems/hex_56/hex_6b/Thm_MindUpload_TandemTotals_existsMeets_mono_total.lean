-- Prove2me | Theorems.hex_56.hex_6b.Thm_MindUpload_TandemTotals_existsMeets_mono_total
-- name    : MindUpload.TandemTotals.existsMeets_mono_total
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-10T07:29:33.703509+00:00
-- url     : https://prove2.me/theorems/566b257a-2443-57a8-b016-dbff1e24ca9c
-- title:
--   Tandem deadlines: monotonicity of the existential meeting property in the totals
-- statement:
--   *Lefebvre's variations — posed by Erwan Lefebvre.*
--
--   **Monotonicity, existence side.** With the tandem-profile notation of `MindUpload.TandemTotals` (profiles $f,g$ with caps and totals, finish time, deadline $\mathrm{Meets}$), the proved characterisation `exactTandemDeadlinesV2` describes when some pair of profiles meets a deadline.
--
--   This variation is the mirror of the universal monotonicity just posed as `universalMeets_mono_total`: writing $E(T_A,T_B)$ for existence of a meeting pair with totals $T_A,T_B$,
--
--   $$T_A\le T_A'\ \Longrightarrow\ (E(T_A',T_B)\Rightarrow E(T_A,T_B)),\qquad
--   T_B\le T_B'\ \Longrightarrow\ (E(T_A,T_B')\Rightarrow E(T_A,T_B)).$$
--
--   Smaller totals are easier to schedule, so feasibility at larger totals implies feasibility at smaller ones. The direction has been verified by exhaustive enumeration of profiles for $n\le 3$ and caps $\le 3$. A disproof would be explicit small parameters and profiles witnessing failure.
--
--   **Formalization Note.** `Profile`, `finish` and `Meets` are those of `Definitions.Def_MindUpload_TandemTotals_ProfileFinish`; totals satisfy $T\le n\cdot c$ as in the proved characterisation.
--
--   **Why this is a variation.** Why this is a variation. The exact characterisation was proved in the December 2026 MindUpload wave; this poses its existential monotone consequence, the form used when a workload total is revised downward and a schedule must be recycled.
--
--   **Attribution.** Series *Lefebvre's variations*, posed by Erwan Lefebvre. Each variation builds on theorems already proved on the platform and is posed to be proved or disproved by the community.
-- source:
--   Variation on MindUpload.TandemTotals.exactTandemDeadlinesV2 (Proved on Prove2Me, Dec 2026), Definitions.Def_MindUpload_TandemTotals_ProfileFinish. Posed by Erwan Lefebvre (series Lefebvre's variations).

import Definitions.hex_b6.hex_97.Def_MindUpload_TandemTotals_ProfileFinish
import Mathlib.Data.Nat.Init

namespace MindUpload.TandemTotals

/-- Monotonicity of the existential tandem-deadline predicate in the two totals,
the mirror of `universalMeets_mono_total` for the existence side of
`exactTandemDeadlinesV2` (Proved): meeting the deadline with larger totals
implies meeting it with smaller totals. -/
theorem existsMeets_mono_total (n capA capB totalA totalA' totalB totalB' deadline : ℕ)
    (hA : totalA ≤ n * capA) (hA' : totalA' ≤ n * capA)
    (hB : totalB ≤ n * capB) (hB' : totalB' ≤ n * capB)
    (hleA : totalA ≤ totalA') (hleB : totalB ≤ totalB') :
    ((∃ f g : ℕ → ℕ, Profile n capA totalA' f ∧ Profile n capB totalB g ∧
        Meets n deadline f g) →
      (∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g)) ∧
    ((∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB' g ∧
        Meets n deadline f g) →
      (∃ f g : ℕ → ℕ, Profile n capA totalA f ∧ Profile n capB totalB g ∧
        Meets n deadline f g)) := by sorry

end MindUpload.TandemTotals
