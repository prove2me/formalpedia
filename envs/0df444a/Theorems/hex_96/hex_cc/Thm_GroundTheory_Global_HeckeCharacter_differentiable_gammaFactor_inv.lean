-- Prove2me | Theorems.hex_96.hex_cc.Thm_GroundTheory_Global_HeckeCharacter_differentiable_gammaFactor_inv
-- name    : GroundTheory.Global.HeckeCharacter.differentiable_gammaFactor_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:59:29.570358+00:00
-- url     : https://prove2.me/theorems/96ccabfa-0b3e-5c10-a114-101730610dd7
-- title:
--   Hecke Character: differentiable gamma Factor inv
-- statement:
--   The Hecke Character construction uses the differentiable gamma Factor inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L56-L65

import Mathlib
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)

theorem GroundTheory.Global.HeckeCharacter.differentiable_gammaFactor_inv : Differentiable ℂ fun s ↦ (χ.gammaFactor s)⁻¹ := by sorry
