-- Prove2me | Theorems.hex_9a.hex_8d.Thm_GroundTheory_Automorphic_Parabolic_exponent_antisymm
-- name    : GroundTheory.Automorphic.Parabolic.exponent_antisymm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:44:20.581143+00:00
-- url     : https://prove2.me/theorems/9a8d103f-8cbc-56b4-83e9-e0f0ff496674
-- title:
--   Parabolic: exponent antisymm
-- statement:
--   The Parabolic construction uses the exponent antisymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GeometricLemmaNormal.lean#L64-L68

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
open Measures
variable {n : ℕ}

theorem GroundTheory.Automorphic.Parabolic.exponent_antisymm (γ δ : Fin n → ℕ) (p : Fin n × Fin n) :
    (leftExponent γ δ p : ℤ) - leftExponent γ δ p.swap =
      (rightExponent γ δ p : ℤ) - rightExponent γ δ p.swap := by sorry
