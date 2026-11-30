-- Prove2me | Theorems.hex_81.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_SphereMean_continuous_sqNorm_309bdd8d6577
-- name    : P2M_GroundTheory_Heights__Heights_SphereMean_continuous_sqNorm_309bdd8d6577
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T00:07:43.999275+00:00
-- url     : https://prove2.me/theorems/818f4444-5a12-4700-87b0-15c4ba2391a9
-- title:
--   P2 M Ground Theory Heights  Heights Sphere Mean continuous sq Norm 309bdd8d6577: P2 M Ground Theory Heights  Heights Sphere Mean continuous sq Norm 309bdd8d6577
-- statement:
--   The P2 M Ground Theory Heights  Heights Sphere Mean continuous sq Norm 309bdd8d6577 construction uses the P2 M Ground Theory Heights  Heights Sphere Mean continuous sq Norm 309bdd8d6577 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/SphereMeanVol.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/SphereMeanVol.lean#L55-L57

import Mathlib
import Definitions.hex_f0.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Statements
import Definitions.hex_eb.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SphereMeanVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Measure Set
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.SphereMean

theorem P2M_GroundTheory_Heights__Heights_SphereMean_continuous_sqNorm_309bdd8d6577 (n : ℕ) : Continuous (sqNorm (n := n)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SphereMean».«continuous_sqNorm» := P2M_GroundTheory_Heights__Heights_SphereMean_continuous_sqNorm_309bdd8d6577
