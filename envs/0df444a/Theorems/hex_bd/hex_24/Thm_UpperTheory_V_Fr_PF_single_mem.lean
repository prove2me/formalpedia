-- Prove2me | Theorems.hex_bd.hex_24.Thm_UpperTheory_V_Fr_PF_single_mem
-- name    : UpperTheory.V.Fr.PF.single_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:27:07.512025+00:00
-- url     : https://prove2.me/theorems/bd244962-6c48-58fe-adb4-3eaa64f0f448
-- title:
--   PF: single mem
-- statement:
--   The PF construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EntryMod.lean#L31-L41

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_6c.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EntryMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Fr UpperTheory.V.Fr.PF
variable {G C K : Type} [Monoid G] [CommRing C] [CommRing K] [Algebra C K] {n : ℕ}
  (r : G →* Matrix (Fin n) (Fin n) K)
variable {r}

theorem UpperTheory.V.Fr.PF.single_mem (hE : ∀ i, Matrix.single i i (1 : K) ∈ Submodule.span C (Set.range r)) {i j : Fin n} {x : K}
    (hx : x ∈ Submodule.span C (Set.range fun g => r g i j)) :
    Matrix.single i j x ∈ Submodule.span C (Set.range r) := by sorry
