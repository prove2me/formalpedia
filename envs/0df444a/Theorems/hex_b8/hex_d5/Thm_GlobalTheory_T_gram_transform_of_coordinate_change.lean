-- Prove2me | Theorems.hex_b8.hex_d5.Thm_GlobalTheory_T_gram_transform_of_coordinate_change
-- name    : GlobalTheory.T.gram_transform_of_coordinate_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:33:30.585863+00:00
-- url     : https://prove2.me/theorems/b8d5ad89-950f-5f83-b33f-6785d3a551a9
-- title:
--   T: gram transform of coordinate change
-- statement:
--   The T construction uses the gram transform of coordinate change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramTransformOfCoordinateChangeStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GramTransformOfCoordinateChangeStatement.lean#L11-L12

import Mathlib
import Definitions.hex_74.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChange
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_transform_of_coordinate_change : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (x : ToroidalCompactificationData s) (f f' : (s.fd k).dom), s.zOf L k f = s.zOf L k f' → ∀ t, (∀ T, coW (s.fd k) s.j_le f'.1 (s.lab L k t) * T = coW (s.fd k) s.j_le f.1 (s.lab L k t) → x.gramW L k f t = Tᴴ * x.gramW L k f' t * T) ∧ ∀ T, coOm (s.fd k) s.j_le f'.1 (s.lab L k t) * T = coOm (s.fd k) s.j_le f.1 (s.lab L k t) → x.gramOm L k f t = Tᴴ * x.gramOm L k f' t * T := by sorry
