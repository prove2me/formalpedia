-- Prove2me | Theorems.hex_bd.hex_29.Thm_P2M_GlobalTheory_ThK_Dbl_sfin__e3ea9f00cab7
-- name    : P2M_GlobalTheory_ThK_Dbl_sfin__e3ea9f00cab7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:19.850096+00:00
-- url     : https://prove2.me/theorems/bd297f3e-b207-59ea-8560-e72b6f235f51
-- title:
--   P2 M Global Theory Th K Dbl sfin  e3ea9f00cab7: P2 M Global Theory Th K Dbl sfin  e3ea9f00cab7
-- statement:
--   The P2 M Global Theory Th K Dbl sfin  e3ea9f00cab7 construction uses the P2 M Global Theory Th K Dbl sfin  e3ea9f00cab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CuspLift.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CuspLift.lean#L47-L48

import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Definitions.hex_af.hex_3b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PolZero
import Definitions.hex_04.hex_84.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CuspLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEnd (unipU IsCusp)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ} {χ : Chr F E} {s₀ : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}

theorem P2M_GlobalTheory_ThK_Dbl_sfin__e3ea9f00cab7 {A : Type} [Group A] [TopologicalSpace A] [LocallyCompactSpace A] [SecondCountableTopology A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsHaarMeasure] : SFinite μ := by sorry

alias «GlobalTheory».«ThK».«Dbl».«sfin'» := P2M_GlobalTheory_ThK_Dbl_sfin__e3ea9f00cab7
