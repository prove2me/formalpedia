-- Prove2me | Theorems.hex_86.hex_8c.Thm_GlobalTheory_ColNorms_sqAt_smul
-- name    : GlobalTheory.ColNorms.sqAt_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:41:31.541266+00:00
-- url     : https://prove2.me/theorems/868ccb9a-b9ae-5fa2-a256-f41009fcc7d3
-- title:
--   Col Norms: sq At smul
-- statement:
--   The Col Norms construction uses the sq At smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCConstMul.lean#L34-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetCConstMul.lean#L34-L46

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_f5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetMapCoeffSpaceOfJetStepPartitionTriplesStatement
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSqStatement
import Definitions.hex_0c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAtZeroReindexEqTaylorCoefficientStatement
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetFinsetLinearCombinationStatement
import Definitions.hex_8b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicNumbersExtensionConjVacuumNormSqStatement
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGroStatement
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationClosedUnderBoundedCombinationStatement
import Definitions.hex_25.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeTransportPreservesSelfDualStatement
import Definitions.hex_8e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetIndicatorThetaTorsionTranslatesStatement
import Definitions.hex_ba.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSemilocalHomLatticeClassesModStatement
import Definitions.hex_3c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatSumThIndRegroupStatement
import Definitions.hex_cb.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuumStatement
import Definitions.hex_9e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientGramPosSemidefAndNormAtPlaceStatement
import Definitions.hex_8c.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetCConstMul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ColNorms

theorem GlobalTheory.ColNorms.sqAt_smul {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (σ : K →+* ℂ) (a : K)
    (x : Formalism.L2.DIV.VV K lam) : sqAt σ lam (a • x) = ‖σ a‖ ^ 2 * sqAt σ lam x := by sorry
