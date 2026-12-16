-- Prove2me | Theorems.hex_90.hex_9c.Thm_GlobalTheory_EtaleCoordSpread_exists_away_etale
-- name    : GlobalTheory.EtaleCoordSpread.exists_away_etale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:22:16.989588+00:00
-- url     : https://prove2.me/theorems/909cae90-6b90-5916-88cb-c834a64a0717
-- title:
--   Etale Coord Spread: exists away etale
-- statement:
--   The Etale Coord Spread construction uses the exists away etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordinatesKaehlerBasis.lean#L46-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleCoordinatesKaehlerBasis.lean#L46-L123

import Mathlib
import Definitions.hex_9a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGeneratorsResidueBasis
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_c2.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordinatesKaehlerBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Polynomial
open GlobalTheory GlobalTheory.EtaleCoordSpread
open KaehlerDifferential TensorProduct

theorem GlobalTheory.EtaleCoordSpread.exists_away_etale : ∀ (R B K : Type) [CommRing R] [CommRing B] [Field K] [Algebra R B] [Algebra B K] [Algebra.Smooth R B] (d : ℕ) (t : Fin d → B), Module.finrank K (K ⊗[B] Ω[B⁄R]) = d → LinearIndependent K (fun a => (1 : K) ⊗ₜ[B] KaehlerDifferential.D R B (t a)) → ∃ h : B, algebraMap B K h ≠ 0 ∧ (MvPolynomial.eval₂Hom (algebraMap R (Localization.Away h)) (fun a => algebraMap B (Localization.Away h) (t a))).Etale := by sorry
