-- Prove2me | Theorems.hex_b6.hex_72.Thm_GlobalTheory_DownLift_SplitGen_exists_coord
-- name    : GlobalTheory.DownLift.SplitGen.exists_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:30:38.623167+00:00
-- url     : https://prove2.me/theorems/b672ddfb-fc81-5518-b65d-4331cb70838a
-- title:
--   Split Gen: exists coord
-- statement:
--   The Split Gen construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationSplitPlaceOffLevels.lean#L168-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaFunctionLocalGenerationSplitPlaceOffLevels.lean#L168-L231

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_3d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvariantForm
import Definitions.hex_9d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvalVAlgebraMapMem
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSameImagesMatrix
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitFrameSelfDualLatticeCompletion
import Definitions.hex_ba.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLatticeIffIntegralMatrixSplitChart
import Definitions.hex_25.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialIffGIntOfSuppAtSplit
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_52.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FockVectorsChainIsVacuumOffThetaLevels
import Definitions.hex_77.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionLiftPairStepVectorInvLevelChar
import Definitions.hex_68.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevel
import Definitions.hex_ec.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGenerated
import Definitions.hex_88.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLocalGenerationSplitPlaceOffLevels
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_48.hex_9f.Thm_GlobalTheory_DualPairCompare_exists_coord
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_7a.hex_08.Thm_GlobalTheory_SplitCoord_exists_coord
import Theorems.hex_cc.hex_da.Thm_GlobalTheory_SplitOffPlaces_exists_coord
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_VacuumLine_exists_coord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.SplitGen
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {e : AE D}
open GlobalTheory.SplitHecke GlobalTheory.SplitLinear

theorem GlobalTheory.DownLift.SplitGen.exists_coord (S T : HSp D) (he : IsSplitIdem D e) :
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (τ : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v) →+ WO S T),
      (∀ m, IsHalf e (τ m)) ∧ (∀ x, IsHalf e x → ∃ m, τ m = x) ∧
      (∀ m, τ m ∈ lat0 S T ↔ ∃ z : Matrix (Fin S.rank) (Fin T.rank) (Ov D v), m = z.map (algebraMap (Ov D v) (Fv D.host.F v))) ∧
      (∀ k : GL (Fin S.rank) (Ov D v), ∃ g : GA D S, SuppAt e S g ∧ g ∈ KsphC S ∅ ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T g⁻¹ 1⁻¹ (τ m) =
          τ ((((k : Matrix (Fin S.rank) (Fin S.rank) (Ov D v)).map (algebraMap (Ov D v) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin S.rank) (Fv D.host.F v)) * m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v))))  ∧
      ∀ γ : GL (Fin T.rank) (Fv D.host.F v), ∃ h : GA D T, SuppAt e T h ∧
        ∀ m : Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v), actO S T 1⁻¹ h⁻¹ (τ m) =
          τ (m * (γ : Matrix (Fin T.rank) (Fin T.rank) (Fv D.host.F v)) :
            Matrix (Fin S.rank) (Fin T.rank) (Fv D.host.F v)) := by sorry
