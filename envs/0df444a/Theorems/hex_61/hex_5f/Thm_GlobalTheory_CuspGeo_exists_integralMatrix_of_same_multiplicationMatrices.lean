-- Prove2me | Theorems.hex_61.hex_5f.Thm_GlobalTheory_CuspGeo_exists_integralMatrix_of_same_multiplicationMatrices
-- name    : GlobalTheory.CuspGeo.exists_integralMatrix_of_same_multiplicationMatrices
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:40:24.543122+00:00
-- url     : https://prove2.me/theorems/615f35c6-4882-5408-8fe2-0914e4b001f1
-- title:
--   Cusp Geo: exists integral Matrix of same multiplication Matrices
-- statement:
--   The Cusp Geo construction uses the exists integral Matrix of same multiplication Matrices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralMatrixRelatingIntegralVectorZBases.lean#L8-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIntegralMatrixRelatingIntegralVectorZBases.lean#L8-L88

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralMatrixRelatingIntegralVectorZBases
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
open GlobalTheory GlobalTheory.CuspGeo

theorem GlobalTheory.CuspGeo.exists_integralMatrix_of_same_multiplicationMatrices {E : Type*} [Field E] [NumberField E] {n N : ℕ}
    (e e₀ : Fin N → Fin n → E) (hli : LinearIndependent ℤ e)
    (he : ∀ u : Fin n → E, (∀ i, IsIntegral ℤ (u i)) ↔ ∃ z : Fin N → ℤ, u = ∑ i, z i • e i)
    (he₀ : ∀ u : Fin n → E, (∀ i, IsIntegral ℤ (u i)) ↔ ∃ z : Fin N → ℤ, u = ∑ i, z i • e₀ i)
    (h : ∀ (k : Module.Free.ChooseBasisIndex ℤ (𝓞 E)) (j : Fin N) (z : Fin N → ℤ),
      (integralBasis E k : E) • e j = ∑ i, z i • e i → (integralBasis E k : E) • e₀ j = ∑ i, z i • e₀ i) :
    ∃ M : Matrix (Fin n) (Fin n) E, (∀ i j, IsIntegral ℤ (M i j)) ∧ ∀ j, M *ᵥ e j = e₀ j := by sorry
