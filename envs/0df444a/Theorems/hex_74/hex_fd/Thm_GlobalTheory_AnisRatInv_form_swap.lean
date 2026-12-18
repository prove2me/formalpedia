-- Prove2me | Theorems.hex_74.hex_fd.Thm_GlobalTheory_AnisRatInv_form_swap
-- name    : GlobalTheory.AnisRatInv.form_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T12:23:24.653531+00:00
-- url     : https://prove2.me/theorems/74fdc258-0833-5546-badb-016bfd8d4087
-- title:
--   Anis Rat Inv: form swap
-- statement:
--   The Anis Rat Inv construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSmulLeft.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormSmulLeft.lean#L62-L70

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_13.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionPairStatement
import Definitions.hex_62.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapAdaptedPlaneContinuous
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormSmulLeft
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_77.hex_a7.Thm_GlobalTheory_AdaptedPlaneBasis_form_swap
import Theorems.hex_e3.hex_bc.Thm_GlobalTheory_ArchSch_OrthPlane_form_swap
import Theorems.hex_74.hex_4d.Thm_GlobalTheory_DiagLagrMove_form_swap
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_LagrFrame_form_swap
import Theorems.hex_d7.hex_5c.Thm_GlobalTheory_PlaneLeviExt_form_swap
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap
import Theorems.hex_7d.hex_37.Thm_GlobalTheory_ThK_AdaptEv_VacIso_form_swap
import Theorems.hex_27.hex_c7.Thm_GlobalTheory_ThK_FrameGram_form_swap
import Theorems.hex_2c.hex_44.Thm_GlobalTheory_ThK_PlaneBij_form_swap
import Theorems.hex_e8.hex_43.Thm_GlobalTheory_ThK_TorusCentre_form_swap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.AnisRatInv
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AnisRatInv.form_swap (σ : E →ₐ[F] E) (hσ : ∀ a, σ (σ a) = a) {d : ℕ} {J : Matrix (Fin d) (Fin d) E}
    (hJ : ∀ i j, σ (J j i) = -J i j) (v w : Fin d → E) : form σ J w v = -σ (form σ J v w) := by sorry
