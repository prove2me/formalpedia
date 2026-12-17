-- Prove2me | Theorems.hex_54.hex_83.Thm_GlobalTheory_DivSecAtlas_isBdSec_atlasOf
-- name    : GlobalTheory.DivSecAtlas.isBdSec_atlasOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:05:44.911996+00:00
-- url     : https://prove2.me/theorems/5483af19-dd87-59fa-a290-5f5aaef28a08
-- title:
--   Div Sec Atlas: is Bd Sec atlas Of
-- statement:
--   The Div Sec Atlas construction uses the is Bd Sec atlas Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L83-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBoundedSectionLogNorm.lean#L83-L104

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

theorem GlobalTheory.DivSecAtlas.isBdSec_atlasOf : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (m : ℕ) (C : Fin m → Closeds Y.X) (n : Fin m → Pts Y σ → ℝ), (∀ i, IsDivNorm (Y.an σ) (C i) (n i)) → (∀ i, genericPoint Y.X ∉ C i) → ∃ (L : LocPot (Pts Y σ)) (t : Pts Y σ → Pts Y σ → ℂ), IsBdSec (atlasOf Y σ) {z | ∃ i, under z ∈ C i} (fun z => Real.exp 1 - Real.log ((∏ i, n i z) ^ 2)) L t := by sorry
