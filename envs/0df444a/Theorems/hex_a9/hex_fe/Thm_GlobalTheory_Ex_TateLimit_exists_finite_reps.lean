-- Prove2me | Theorems.hex_a9.hex_fe.Thm_GlobalTheory_Ex_TateLimit_exists_finite_reps
-- name    : GlobalTheory.Ex.TateLimit.exists_finite_reps
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:10:41.737133+00:00
-- url     : https://prove2.me/theorems/a9fee623-bc7e-5036-85a4-3defa987546a
-- title:
--   Tate Limit: exists finite reps
-- statement:
--   The Tate Limit construction uses the exists finite reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLimitPointTateIsoSequence.lean#L11-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLimitPointTateIsoSequence.lean#L11-L27

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_31.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLimitPointTateIsoSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.TateLimit

theorem GlobalTheory.Ex.TateLimit.exists_finite_reps (L : Type) [AddCommGroup L] [Module.Finite ℤ L] {M : ℕ} (hM : 0 < M) :
    ∃ (A : Type) (_ : Finite A) (r : A → L), ∀ a, ∃ x b, a = r x + M • b := by sorry
