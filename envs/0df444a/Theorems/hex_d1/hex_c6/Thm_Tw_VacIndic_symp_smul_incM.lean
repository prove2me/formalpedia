-- Prove2me | Theorems.hex_d1.hex_c6.Thm_Tw_VacIndic_symp_smul_incM
-- name    : Tw.VacIndic.symp_smul_incM
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:53:41.102711+00:00
-- url     : https://prove2.me/theorems/d1c6cfe5-4f93-5f27-913e-4dd32bd903d4
-- title:
--   Vac Indic: symp smul inc M
-- statement:
--   The Vac Indic construction uses the symp smul inc M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/EventuallySelfDualLatticeIndicatorIsVacuum.lean#L267-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/EventuallySelfDualLatticeIndicatorIsVacuum.lean#L267-L272

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_63.hex_f1.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_ExistsIntAddConjEqOneOfBaseGood
import Definitions.hex_bd.hex_91.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_EventuallySelfDualLatticeIndicatorIsVacuum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.AdelicU GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Filter Topology
open Tw Tw.VacIndic
open _root_.GlobalTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n d : ℕ}

theorem Tw.VacIndic.symp_smul_incM (σ : E →ₐ[F] E) (θ : E) (A : Matrix (Fin n) (Fin n) E) (B : Matrix (Fin d) (Fin d) E)
    (a a' : AF F) (x y : Matrix (Fin n) (Fin d) E) :
    symp (cA σ) (inclR (F := F) (AF F) θ) (incM F A) (incM F B) (a • incM F x) (a' • incM F y) =
      a * a' * algebraMap F (AF F) (symp σ θ A B x y) := by sorry
