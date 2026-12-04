-- Prove2me | Theorems.hex_be.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_tupOf_cv_e16c8ee7796d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_tupOf_cv_e16c8ee7796d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:28:23.288353+00:00
-- url     : https://prove2.me/theorems/be521491-4b93-5253-a9ce-d118ed8d204e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fth tup Of cv e16c8ee7796d: P2 M Global Theory Companion Theory Hypotheses  One V Fth tup Of cv e16c8ee7796d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fth tup Of cv e16c8ee7796d construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fth tup Of cv e16c8ee7796d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TupOfCv.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TupOfCv.lean#L52-L58

import Mathlib
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_89.hex_18.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourier
import Definitions.hex_71.hex_4c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TraceGramDetNeZero
import Definitions.hex_4d.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsEqAdelicCharMul
import Definitions.hex_2a.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHomeomorphRankOneTuples
import Definitions.hex_b1.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteComponentCoordinatesAction
import Definitions.hex_dc.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TupOfCv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.CompanionTheory.SW.BB
open scoped TensorProduct ENNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_tupOf_cv_e16c8ee7796d {M d : ℕ} (b : Module.Basis (Fin d) F E) (X : Fin 1 → Fin M → AF F ⊗[F] E) :
    tupOf b (cv (AF F) b (X 0)) = X := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Fth».«tupOf_cv» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_tupOf_cv_e16c8ee7796d
