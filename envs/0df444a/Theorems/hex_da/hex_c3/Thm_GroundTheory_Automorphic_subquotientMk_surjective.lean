-- Prove2me | Theorems.hex_da.hex_c3.Thm_GroundTheory_Automorphic_subquotientMk_surjective
-- name    : GroundTheory.Automorphic.subquotientMk_surjective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:23:03.545951+00:00
-- url     : https://prove2.me/theorems/dac3977e-4d3a-5524-9e94-9203ed8798ba
-- title:
--   Automorphic: subquotient Mk surjective
-- statement:
--   The Automorphic construction uses the subquotient Mk surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/FiniteLengthSeries.lean#L28-L29

import Mathlib
import Definitions.hex_dc.hex_d3.Def_GroundTheory_AutomorphicForms_FiniteLengthJacquet
import Definitions.hex_83.hex_13.Def_GroundTheory_AutomorphicForms_FiniteLengthPieces
import Definitions.hex_6c.hex_ff.Def_GroundTheory_AutomorphicForms_FiniteLengthSeries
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
open Function Parabolic
universe u
variable {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V}

theorem GroundTheory.Automorphic.subquotientMk_surjective (A B : Subrepresentation ρ) : Surjective (subquotientMk A B) := by sorry
