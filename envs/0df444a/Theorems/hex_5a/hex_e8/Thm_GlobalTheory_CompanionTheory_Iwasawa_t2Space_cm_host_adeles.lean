-- Prove2me | Theorems.hex_5a.hex_e8.Thm_GlobalTheory_CompanionTheory_Iwasawa_t2Space_cm_host_adeles
-- name    : GlobalTheory.CompanionTheory.Iwasawa.t2Space_cm_host_adeles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:06:14.918401+00:00
-- url     : https://prove2.me/theorems/5ae8c051-e90b-5f7f-b0e3-62a750411e86
-- title:
--   Iwasawa: t2 Space cm host adeles
-- statement:
--   The Iwasawa construction uses the t2 Space cm host adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightContinuousPos.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeightContinuousPos.lean#L31-L33

import Mathlib
import Definitions.hex_53.hex_b3.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HypothesesE
import Definitions.hex_ef.hex_5f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldC
import Definitions.hex_85.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximalStatement
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPos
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Iwasawa
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.CompanionTheory.Iwasawa.t2Space_cm_host_adeles : T2Space (AE F E) := by sorry
