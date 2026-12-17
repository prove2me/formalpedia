-- Prove2me | Theorems.hex_72.hex_4f.Thm_GlobalTheory_DivSecAtlas_exists_pt_not_mem
-- name    : GlobalTheory.DivSecAtlas.exists_pt_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:23:26.06084+00:00
-- url     : https://prove2.me/theorems/724ffd1a-38d5-594a-8530-b404ba520983
-- title:
--   Div Sec Atlas: exists pt not mem
-- statement:
--   The Div Sec Atlas construction uses the exists pt not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L71-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L71-L81

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_e4.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothRatioOfLocalGeneratorsStatement
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_33.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComplexPointsNonemptyDenseVariety
import Definitions.hex_7c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundedSectionLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivSecAtlas
open scoped ContDiff

theorem GlobalTheory.DivSecAtlas.exists_pt_not_mem {F : Type} [Field F] {Y : Var F} (σ : F →+* ℂ) {m : ℕ} {C : Fin m → Closeds Y.X}
    (hgen : ∀ i, genericPoint Y.X ∉ C i) : ∃ z : Pts Y σ, ∀ i, under z ∉ C i := by sorry
