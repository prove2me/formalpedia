-- Prove2me | Theorems.hex_4b.hex_1f.Thm_GlobalTheory_SiegelAvgCore_sliceAdm
-- name    : GlobalTheory.SiegelAvgCore.sliceAdm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:52:30.560485+00:00
-- url     : https://prove2.me/theorems/4b1f3d0b-f3b6-59c0-860b-ea16b9b241ff
-- title:
--   Siegel Avg Core: slice Adm
-- statement:
--   The Siegel Avg Core construction uses the slice Adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneLift.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneLift.lean#L22-L41

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_68.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionGlobalFactorStatement
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPairDescentModelStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceNondegeneratePartialFourierIntegralStatement
import Definitions.hex_e1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneLift
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.SiegelAvgCore

theorem GlobalTheory.SiegelAvgCore.sliceAdm {F : Type} [Field F] [NumberField F] {κ κa κb : Type} [Fintype κ] [Fintype κa] [Fintype κb]
    (ε : κ ≃ κa ⊕ κb) (l : ((κb → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm κb) :
    l ∘ₗ LinearMap.funLeft ℂ ℂ (fun v => GlobalTheory.ThK.Adapt.glue ε 0 v) ∈ (adeleClass F).adm κ := by sorry
