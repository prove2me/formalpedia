-- Prove2me | Theorems.hex_86.hex_f8.Thm_GroundTheory_Global_thetaIntegrand_inv
-- name    : GroundTheory.Global.thetaIntegrand_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:45.112136+00:00
-- url     : https://prove2.me/theorems/86f8173b-13b6-56fb-a002-d6ee6aecf377
-- title:
--   Global: theta Integrand inv
-- statement:
--   The Global construction uses the theta Integrand inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L207-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/TateTheta.lean#L207-L223

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem GroundTheory.Global.thetaIntegrand_inv (w : InfinitePlace K) {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) (u : normOneSubgroup K) :
    thetaIntegrand w F χ t⁻¹ u =
      ((t : ℝ) : ℂ) * thetaIntegrand w (adelicFourier K F) χ⁻¹ t u⁻¹ := by sorry
