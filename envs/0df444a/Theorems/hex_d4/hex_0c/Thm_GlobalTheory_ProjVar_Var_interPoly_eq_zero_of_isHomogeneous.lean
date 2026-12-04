-- Prove2me | Theorems.hex_d4.hex_0c.Thm_GlobalTheory_ProjVar_Var_interPoly_eq_zero_of_isHomogeneous
-- name    : GlobalTheory.ProjVar.Var.interPoly_eq_zero_of_isHomogeneous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:00:33.239259+00:00
-- url     : https://prove2.me/theorems/d40c0c01-3a92-58d6-a76f-a47c49e80c78
-- title:
--   Var: inter Poly eq zero of is Homogeneous
-- statement:
--   The Var construction uses the inter Poly eq zero of is Homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolyEqZeroOfIsHomogeneousNeDim.lean#L9-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InterPolyEqZeroOfIsHomogeneousNeDim.lean#L9-L20

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_78.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterPolyEqZeroOfIsHomogeneousNeDim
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
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var

theorem GlobalTheory.ProjVar.Var.interPoly_eq_zero_of_isHomogeneous (F : Type) [Field F] (Y : Var F) (κ : Type) (gr : κ → Y.Dv) (k : ℕ)
    (P : MvPolynomial κ ℝ) (hP : P.IsHomogeneous k) (hk : k ≠ Y.dim) : Y.interPoly gr P = 0 := by sorry
