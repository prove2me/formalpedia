-- Prove2me | Theorems.hex_c1.hex_46.Thm_GroundTheory_Automorphic_Parabolic_sqrt_identity
-- name    : GroundTheory.Automorphic.Parabolic.sqrt_identity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:47:01.475595+00:00
-- url     : https://prove2.me/theorems/c1468d21-b7b0-53d5-8a8e-f21f779ecba6
-- title:
--   Parabolic: sqrt identity
-- statement:
--   The Parabolic construction uses the sqrt identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L249-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L249-L264

import Mathlib
import Definitions.hex_a3.hex_00.Def_GroundTheory_AutomorphicForms_GeometricLemmaUnnormalized
import Definitions.hex_d9.hex_40.Def_GroundTheory_AutomorphicForms_GeometricLemmaCharacters
import Definitions.hex_d9.hex_97.Def_GroundTheory_AutomorphicForms_GeometricLemmaModular
import Definitions.hex_d8.hex_7c.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellChar
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Definitions.hex_99.hex_eb.Def_GroundTheory_AutomorphicForms_GeometricLemmaNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel
open scoped NNReal
open MeasureTheory Measure Measures
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}

theorem GroundTheory.Automorphic.Parabolic.sqrt_identity {a b c d x : ℝ≥0} (ha : a ≠ 0) (hd : d ≠ 0) (h : x ^ 2 * b * d = c * a) :
    (((NNReal.sqrt a : ℝ) : ℂ))⁻¹ * ((x : ℝ) : ℂ) * ((NNReal.sqrt b : ℝ) : ℂ) =
      ((NNReal.sqrt c : ℝ) : ℂ) * (((NNReal.sqrt d : ℝ) : ℂ))⁻¹ := by sorry
