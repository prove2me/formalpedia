-- Prove2me | Theorems.hex_5d.hex_44.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_cv_tupOf_edb29dddb686
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_cv_tupOf_edb29dddb686
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:28:51.869349+00:00
-- url     : https://prove2.me/theorems/5d44f744-7ae5-5a40-a418-6de51379db77
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Fth cv tup Of edb29dddb686: P2 M Global Theory Companion Theory Hypotheses  One V Fth cv tup Of edb29dddb686
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Fth cv tup Of edb29dddb686 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Fth cv tup Of edb29dddb686 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TupOfCv.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TupOfCv.lean#L44-L50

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_cv_tupOf_edb29dddb686 {M d : ℕ} (b : Module.Basis (Fin d) F E) (u : Fin M × Fin d → AF F) :
    cv (AF F) b (tupOf b u 0) = u := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Fth».«cv_tupOf» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Fth_cv_tupOf_edb29dddb686
