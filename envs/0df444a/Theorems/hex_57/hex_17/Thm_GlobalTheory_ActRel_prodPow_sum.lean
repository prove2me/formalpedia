-- Prove2me | Theorems.hex_57.hex_17.Thm_GlobalTheory_ActRel_prodPow_sum
-- name    : GlobalTheory.ActRel.prodPow_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:37:47.176419+00:00
-- url     : https://prove2.me/theorems/57171486-3ba4-4661-b7f4-671dcb6a2b77
-- title:
--   Act Rel: prod Pow sum
-- statement:
--   The Act Rel construction uses the prod Pow sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeRingActionIffEndomorphismRelations.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeRingActionIffEndomorphismRelations.lean#L38-L42

import Mathlib
import Definitions.hex_6e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomProdPow
import Definitions.hex_db.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeRingActionIffEndomorphismRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc GlobalTheory.ActFin
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.ActRel
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]

theorem GlobalTheory.ActRel.prodPow_sum {r : ℕ} (f : Fin r → (A ⟶ A)) {J : Type} (s : Finset J) (g : J → Fin r → ℤ) :
    prodPow f (∑ i ∈ s, g i) = ∏ i ∈ s, prodPow f (g i) := by sorry
