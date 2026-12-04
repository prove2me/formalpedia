-- Prove2me | Theorems.hex_72.hex_e8.Thm_GlobalTheory_FlagPush_val_spMap_pt
-- name    : GlobalTheory.FlagPush.val_spMap_pt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:57:10.207415+00:00
-- url     : https://prove2.me/theorems/72e8f671-6827-54ad-96a5-0327fc75a534
-- title:
--   Flag Push: val sp Map pt
-- statement:
--   The Flag Push construction uses the val sp Map pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOfDominantPointAsTriangularMatrix.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagOfDominantPointAsTriangularMatrix.lean#L9-L14

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOfDominantPointAsTriangularMatrix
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
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.val_spMap_pt {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (M : RatModel F Ω) {K : Type} [Field K]
    (σ : Ω →+* K) (x : Ω) : M.val (spMap σ ≫ M.pt) x = σ x := by sorry
