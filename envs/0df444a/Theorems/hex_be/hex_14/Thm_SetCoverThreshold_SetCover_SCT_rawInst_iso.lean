-- Prove2me | Theorems.hex_be.hex_14.Thm_SetCoverThreshold_SetCover_SCT_rawInst_iso
-- name    : SetCoverThreshold.SetCover.SCT.rawInst_iso
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:27.261132+00:00
-- url     : https://prove2.me/theorems/be143ac8-8075-4eb9-a7ac-b14cd19a81fa
-- title:
--   The explicit instance is a relabelling of Feiges instance
-- statement:
--   Let $\varphi$ be a 3CNF-5 formula, $\ell,k,t$ natural numbers and $P$ a partition system $B(m',2^\ell,k,d)$, used for every random string. Let $I=\mathrm{rawInst}$ be the explicit instance built from the raw clauses of $\varphi$, the code $\mathrm{hcode}_t$ and the table of $P$, and let $J=\mathrm{scInst}(\varphi,\mathrm{hcode}_t,P)$ be the instance of Feige's Section 4. Then
--
--   1. $I$ and $J$ have the same number of points;
--   2. $I$ is coverable iff $J$ is;
--   3. for every $s$, $I$ has a cover with at most $s$ sets iff $J$ has one.
--
--   So all cover-size statements about Feige's instance transfer to the explicit, computable instance.
--
--   **Formalization Note** Machines are the one-tape Turing machines of `CookPvsNP`; the encodings `encList`, `encPair`, `encBool`, `encUnary`, `encBits` are those of Complexitylib. The objects $\mathrm{qbound}$, $\mathrm{padQ}$, $\mathrm{mealy}$, $\mathrm{bpair}$, $\mathrm{rawInst}$, $\mathrm{buildCNF}$, … are defined in the platform definition `SetCoverThreshold_SetCover_SCT_Defs`.
-- source:
--   Feige 1998, A Threshold of ln n for Approximating Set Cover, J. ACM 45(4):634-652, Section 4, the reduction, p. 645

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs
import Definitions.hex_00.hex_9d.Def_SetCoverThreshold_SetCover_Reduction
import Definitions.hex_11.hex_5c.Def_SetCoverThreshold_SetCover_Theorem44
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT

open CookPvsNP Turing.MultiTapeTM

/-- the explicit instance is a relabelling of `scInst`. -/
theorem rawInst_iso (φ : Formula5) (ℓ k m' d t : ℕ) (P : PartitionSystem m' (2 ^ ℓ) k d) :
    (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').n =
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).n ∧
      ((rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').Coverable ↔
        (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).Coverable) ∧
      ∀ s : ℕ, (∃ C, (rawInst φ.toCNF ℓ k (hcodeRaw t) (tableNat P) m').IsCover C ∧ C.card ≤ s) ↔
        (∃ C, (scInst φ (fun (i : Fin k) (j : Fin ℓ) => hcodeRaw t i j) (fun _ => P)).IsCover C ∧
          C.card ≤ s) := by sorry

end SetCoverThreshold.SetCover.SCT
