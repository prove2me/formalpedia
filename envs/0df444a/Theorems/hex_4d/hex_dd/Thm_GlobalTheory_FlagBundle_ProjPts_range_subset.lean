-- Prove2me | Theorems.hex_4d.hex_dd.Thm_GlobalTheory_FlagBundle_ProjPts_range_subset
-- name    : GlobalTheory.FlagBundle.ProjPts.range_subset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:22:29.930869+00:00
-- url     : https://prove2.me/theorems/4ddd4862-b228-5fb0-8f9b-63c0b2cf7302
-- title:
--   Proj Pts: range subset
-- statement:
--   The Proj Pts construction uses the range subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjectiveBundlePointsOfRationalModel.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjectiveBundlePointsOfRationalModel.lean#L40-L43

import Mathlib
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
import Definitions.hex_0a.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjectiveBundlePointsOfRationalModel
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
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.FlagBundle GlobalTheory.FlagBundle.ProjPts
open GlobalTheory.ZH.RatModel GlobalTheory.Points
variable {F Ω Ω' : Type} [Field F] [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
  {M : RatModel F Ω} {M' : RatModel F Ω'} {φ : Ω →ₐ[F] Ω'} {f : M'.Z ⟶ M.Z}
variable {K : Type} [Field K]

theorem GlobalTheory.FlagBundle.ProjPts.range_subset {p : Sp K ⟶ M.Z} {U : M.Z.Opens} (h : p (IsLocalRing.closedPoint K) ∈ U) :
    Set.range p ⊆ U := by sorry
