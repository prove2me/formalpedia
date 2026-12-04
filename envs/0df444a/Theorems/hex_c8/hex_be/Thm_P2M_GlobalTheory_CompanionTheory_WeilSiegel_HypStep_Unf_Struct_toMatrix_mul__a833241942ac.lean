-- Prove2me | Theorems.hex_c8.hex_be.Thm_P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_mul__a833241942ac
-- name    : P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_mul__a833241942ac
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:28:18.413844+00:00
-- url     : https://prove2.me/theorems/c8be4356-45af-5702-b5eb-91e745039b91
-- title:
--   P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix mul  a833241942ac: P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix mul  a833241942ac
-- statement:
--   The P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix mul  a833241942ac construction uses the P2 M Global Theory Companion Theory Weil Siegel Hyp Step Unf Struct to Matrix mul  a833241942ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L578-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinsetFinTwoEqCases.lean#L578-L578

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_mul__a833241942ac (p q : stabilizer₂ R σ J) : matP R σ J (p * q) = matP R σ J p * matP R σ J q := by sorry

alias «GlobalTheory».«CompanionTheory».«WeilSiegel».«HypStep».«Unf».«Struct».«toMatrix_mul₂» := P2M_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_mul__a833241942ac
