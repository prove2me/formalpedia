-- Prove2me | Theorems.hex_b7.hex_2b.Thm_GlobalTheory_NoInvPairing_eq_zero_of_noIntw
-- name    : GlobalTheory.NoInvPairing.eq_zero_of_noIntw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:03:26.23614+00:00
-- url     : https://prove2.me/theorems/b72b3f22-7a68-5bb2-9937-58f3cccb6907
-- title:
--   No Inv Pairing: eq zero of no Intw
-- statement:
--   The No Inv Pairing construction uses the eq zero of no Intw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L195-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L195-L216

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_8e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteDimensionalKill
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommute
import Definitions.hex_49.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeights
import Definitions.hex_61.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockSource
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible Formalism.L2.Theta
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NoInvPairing
variable {p q r s : ℕ} {T₂ : GrpData r s}
variable (R : DSRep T₂)

theorem GlobalTheory.NoInvPairing.eq_zero_of_noIntw (hadm : AdmGK R.HK)
    (hno : ∀ (M : GKMod p q) (f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M.V R.HK.V),
      (∀ Z, f ∘ₗ fockAct1 p q r s Z = TensorProduct.map (M.act Z) LinearMap.id ∘ₗ f) →
      (∀ Y, f ∘ₗ fockAct2 p q r s Y = TensorProduct.map LinearMap.id (R.HK.act Y) ∘ₗ f) → f = 0)
    (b : Pairing p q R) (hb : IsInvPairing R b) : b = 0 := by sorry
