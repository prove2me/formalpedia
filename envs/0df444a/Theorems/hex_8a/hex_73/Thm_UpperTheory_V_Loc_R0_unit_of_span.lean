-- Prove2me | Theorems.hex_8a.hex_73.Thm_UpperTheory_V_Loc_R0_unit_of_span
-- name    : UpperTheory.V.Loc.R0.unit_of_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:38.415675+00:00
-- url     : https://prove2.me/theorems/8a734961-b08d-4e64-b16c-21fa5de03f27
-- title:
--   R0: unit of span
-- statement:
--   The R0 construction uses the unit of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L78-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/BasisOfUnit.lean#L78-L95

import Mathlib
import Definitions.hex_8b.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_BasisOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.R0
variable {Q E F B H : Type} [Field Q] [Field E] [Algebra Q E] [Field F] [Algebra Q F]
  [CommRing B] [Algebra Q B] [Algebra F B] [IsScalarTower Q F B]

theorem UpperTheory.V.Loc.R0.unit_of_span (D : Submodule E (E ⊗[Q] B)) (hD : finrank E D = 1) {m : ℕ} (b : Fin m → B)
    (d : Fin m → E ⊗[Q] B) (hd : ∀ i, d i ∈ D)
    (h : (1 : E ⊗[Q] B) = ∑ i, AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) (LinearMap.mulLeft Q (b i)) (d i)) :
    ∃ x ∈ D, IsUnit x := by sorry
