-- Prove2me | Theorems.hex_d4.hex_db.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RepresentationBounds_killsCoker_M_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.killsCoker_M_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:40.54792+00:00
-- url     : https://prove2.me/theorems/d4db48e2-a6cf-5a44-99eb-dc4427f86e05
-- title:
--   Representation Bounds: kills Coker M iff
-- statement:
--   The Representation Bounds construction uses the kills Coker M iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationBounds.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/RepresentationBounds.lean#L50-L61

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds
open GlobalTheory.BK PowerSeries
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] {η H : ℕ}
omit [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]

theorem GlobalTheory.IndefiniteRowSideFullHecke.RepresentationBounds.killsCoker_M_iff {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ} (F : Hom P Q) (n : ℕ) :
    KillsCoker F.app n P.M Q.M ↔ ∀ q : F.coker, n • q = 0 := by sorry
