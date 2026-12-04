-- Prove2me | Theorems.hex_4f.hex_09.Thm_GlobalTheory_TateCharPoly_IsCharPoly_unique
-- name    : GlobalTheory.TateCharPoly.IsCharPoly.unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T13:44:14.818006+00:00
-- url     : https://prove2.me/theorems/4f099bd5-6dd7-59bc-8546-6602951ac777
-- title:
--   Is Char Poly: unique
-- statement:
--   The Is Char Poly construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RosatiTraces/TateCharPolyStIffIsCharPoly.lean#L43-L47

import Mathlib
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RosatiNormLEOfStarNormLE
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_PublishedTheorems_RosatiTraces_TateCharPolyStIffIsCharPoly
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TateCharPoly
open ThetaDetCompare ThetaCoord
variable {K : Type} [Field K] {P : PolAV (Sp K)}
variable [IsAlgClosed K]

theorem GlobalTheory.TateCharPoly.IsCharPoly.unique (hL : Laws) {ψ : P.A ⟶ P.A} [IsMonHom ψ] {χ χ' : Polynomial ℤ} (h : IsCharPoly P ψ χ)
    (h' : IsCharPoly P ψ χ') : χ = χ' := by sorry
