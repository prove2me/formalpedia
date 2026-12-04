-- Prove2me | Theorems.hex_6b.hex_e1.Thm_GroundTheory_Automorphic_MultiplicityOne_supSum_zero_eq_of_vanish
-- name    : GroundTheory.Automorphic.MultiplicityOne.supSum_zero_eq_of_vanish
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:01.593486+00:00
-- url     : https://prove2.me/theorems/6be14549-64be-57a0-a677-2f0c8258a3a6
-- title:
--   Multiplicity One: sup Sum zero eq of vanish
-- statement:
--   The Multiplicity One construction uses the sup Sum zero eq of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L134-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L134-L146

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.MultiplicityOne.supSum_zero_eq_of_vanish {m : ℕ} {X : Pos n → 𝔸[K]}
    (hX : ∀ p : Pos n, p.1.2.val < m → X p = 0) : supSum 0 X = supSum m X := by sorry
