-- Prove2me | Theorems.hex_ac.hex_2e.Thm_GlobalTheory_IrrRowConcrete_irr_row_closed
-- name    : GlobalTheory.IrrRowConcrete.irr_row_closed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:29:57.516685+00:00
-- url     : https://prove2.me/theorems/ac2e9f67-65df-509f-9f4b-72fc2292964e
-- title:
--   Irr Row Concrete: irr row closed
-- statement:
--   The Irr Row Concrete construction uses the irr row closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IrreducibilityRowOfConcreteAutomorphicData.lean#L18-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IrreducibilityRowOfConcreteAutomorphicData.lean#L18-L41

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_23.hex_4a.Def_Formalism_LocalToGlobal_HilbertRowConditions_AllJoin
import Definitions.hex_11.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_STiesR
import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_7d.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_RowsDef
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
import Definitions.hex_e1.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GapClosed
import Definitions.hex_34.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountConstantsOfSiegelWeil
import Definitions.hex_b8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CountClausesClosed
import Definitions.hex_e0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AllRowsAtRecord
import Definitions.hex_ac.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IrreducibilityRowOfConcreteAutomorphicData
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.GlobalTheoryTheory.ConcN Formalism.L2.GlobalTheoryTheory.AllJoin Formalism.L2.SG.HidaSetting Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.IrrRowConcrete

theorem GlobalTheory.IrrRowConcrete.irr_row_closed : HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → Formalism.L2.SG.RowsDef.RowsFinDim → ∃ cIc : ℝ, 0 < cIc ∧ ∀ 𝒞 : FamClass, (∀ {eps : ℝ} (Fm : FamP eps), 𝒞 Fm → TuSize Fm) → (Closed 𝒞 fun Fm _ => 𝒞 Fm → ∃ x0 : ℝ, ∀ x, Fm.x1 < x → x0 ≤ x → ∀ i : Fm.Ix x, ∃ (X : HidaSetting (Fm.D x i)) (G : GoodOp X) (ι : (Fm.D x i).s.HH ≃ₗᵢ[ℂ] HHX X), AutTie (Fm.D x i) X.B X.pl ∧ RowDictTie X G ι ∧ GlobalTheory.LabPin.LabTie X ι) → Closed 𝒞 fun Fm _ => ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ∃ A : AllRows (Fm.D x i), LabelCountGoodInjective A ∧ AllJoinA A ∧ CountAllRows A (epsC cIc (Fm.D x i).R.r (Fm.D x i).R.f) := by sorry
