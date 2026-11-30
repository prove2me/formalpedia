-- Prove2me | Theorems.hex_61.hex_85.Thm_GroundTheory_Global_HeckeCharacter_infiniteSchwartz_eq_prod
-- name    : GroundTheory.Global.HeckeCharacter.infiniteSchwartz_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:45:18.596349+00:00
-- url     : https://prove2.me/theorems/6185f9d9-20c0-5564-8571-90b343da418f
-- title:
--   Hecke Character: infinite Schwartz eq prod
-- statement:
--   The Hecke Character construction uses the infinite Schwartz eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L30-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/EulerFactorsFourierInfinite.lean#L30-L58

import Mathlib
import Definitions.hex_19.hex_f1.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInfinite
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_42.hex_99.Def_GroundTheory_GlobalFields_TateThesis_GaussianComplexFourier
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_21.hex_25.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace MeasureTheory Complex ComplexConjugate NumberField.mixedEmbedding
open scoped Real FourierTransform Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.infiniteSchwartz_eq_prod (x : mixedSpace K) :
    χ.infiniteSchwartz x =
      (∏ w : {w // IsReal w}, ((x.1 w : ℝ) : ℂ) ^ (χ.infiniteWeight w).natAbs *
        realGaussian (x.1 w)) *
      ∏ w : {w // IsComplex w}, complexGaussian (-χ.infiniteWeight w) (x.2 w) := by sorry
