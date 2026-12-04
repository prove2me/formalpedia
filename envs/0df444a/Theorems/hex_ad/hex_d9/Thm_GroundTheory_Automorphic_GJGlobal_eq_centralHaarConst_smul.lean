-- Prove2me | Theorems.hex_ad.hex_d9.Thm_GroundTheory_Automorphic_GJGlobal_eq_centralHaarConst_smul
-- name    : GroundTheory.Automorphic.GJGlobal.eq_centralHaarConst_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:08:54.179198+00:00
-- url     : https://prove2.me/theorems/add9ac94-eb10-5f1a-be70-8077d5387caf
-- title:
--   GJGlobal: eq central Haar Const smul
-- statement:
--   The GJGlobal construction uses the eq central Haar Const smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L61-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalHaar.lean#L61-L62

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Set
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction RightCosetSpace GroundTheory.Global
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (hn : 0 < n) (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable (ν : Measure (AdelicGLn.AdelicGL K n)) [ν.IsHaarMeasure]

theorem GroundTheory.Automorphic.GJGlobal.eq_centralHaarConst_smul : ν = centralHaarConst hn μ ν • splitHaar (K := K) hn μ := by sorry
