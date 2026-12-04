-- Prove2me | Theorems.hex_97.hex_43.Thm_GlobalTheory_T_interPoly_eq_zero_of_isHomogeneous_ne_dim
-- name    : GlobalTheory.T.interPoly_eq_zero_of_isHomogeneous_ne_dim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:08:40.250739+00:00
-- url     : https://prove2.me/theorems/97431c12-18fe-50b2-b691-40274bedc79a
-- title:
--   T: inter Poly eq zero of is Homogeneous ne dim
-- statement:
--   The T construction uses the inter Poly eq zero of is Homogeneous ne dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolyEqZeroOfIsHomogeneousNeDimStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolyEqZeroOfIsHomogeneousNeDimStatement.lean#L9-L10

import Mathlib
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDim
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDimStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.interPoly_eq_zero_of_isHomogeneous_ne_dim : ∀ (F : Type) [Field F] (Y : Var F) (κ : Type) (gr : κ → Y.Dv) (k : ℕ) (P : MvPolynomial κ ℝ), P.IsHomogeneous k → k ≠ Y.dim → Y.interPoly gr P = 0 := by sorry
