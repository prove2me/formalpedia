-- Prove2me | Theorems.hex_81.hex_83.Thm_P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510
-- name    : P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:03:24.733132+00:00
-- url     : https://prove2.me/theorems/818381e0-d39e-56a5-9580-1cc34695780b
-- title:
--   P2 M Global Theory No Inv Pairing eq zero of no Intw  870288ddb510: P2 M Global Theory No Inv Pairing eq zero of no Intw  870288ddb510
-- statement:
--   The P2 M Global Theory No Inv Pairing eq zero of no Intw  870288ddb510 construction uses the P2 M Global Theory No Inv Pairing eq zero of no Intw  870288ddb510 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NoInvariantPairingSmallerFockSource.lean#L218-L223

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

theorem P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510 {T₀ : GrpData (p * r + q * s) (p * s + q * r)} {T₁ : GrpData p q}
    (F : FockData T₀ T₁ T₂) (hadm : AdmGK R.HK)
    (hno : ∀ (M : GKMod p q) (f : Pol p q r s →ₗ[ℂ] TensorProduct ℂ M.V R.HK.V),
      IsIntw F M R.HK f → f = 0)
    (b : Pairing p q R) (hb : IsInvPairing R b) : b = 0 := by sorry

alias «GlobalTheory».«NoInvPairing».«eq_zero_of_noIntw'» := P2M_GlobalTheory_NoInvPairing_eq_zero_of_noIntw__870288ddb510
