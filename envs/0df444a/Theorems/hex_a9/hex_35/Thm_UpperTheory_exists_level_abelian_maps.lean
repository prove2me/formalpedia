-- Prove2me | Theorems.hex_a9.hex_35.Thm_UpperTheory_exists_level_abelian_maps
-- name    : UpperTheory.exists_level_abelian_maps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T06:53:50.941338+00:00
-- url     : https://prove2.me/theorems/a9354a1a-3b12-524b-a8e5-acc60cf56eb5
-- title:
--   Upper Theory: exists level abelian maps
-- statement:
--   The Upper Theory construction uses the exists level abelian maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLevelAbelianMaps.lean#L13-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsLevelAbelianMaps.lean#L13-L68

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_c4.hex_82.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsMatch
import Definitions.hex_66.hex_c4.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConsAgree
import Definitions.hex_8c.hex_cf.Def_Development_AutomorphicArithmetic_DivisorFrames_NonemptyLevelStructure
import Definitions.hex_59.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSysGlobalModels
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_0f.hex_45.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsLevelAbelianMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
set_option maxHeartbeats 1600000

theorem UpperTheory.exists_level_abelian_maps :
    ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p} {O : Type} [CommRing O] {β : O →+* i₀.c.F} (Z : LocM.Mdl Y i₀) (T : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model (Xo i₀.l) i₀.c β), 1 ≤ Dw.p + Dw.q → ∃ L : GlobalTheory.ConsGeo.Lev Z T, ∀ (τ : (Y Z.i).X ⟶ (Y i₀).X) (mu : SABMap (Y Z.i).t (Y i₀).t τ), IsTrans i₀ Z.i τ mu → (Y Z.i).j ≫ τ = L.r ≫ (Y i₀).j ∧ ∃ ν₂ : SABMap (Y Z.i).oF.t (Y i₀).oF.t L.r, ν₂.φ ≫ (Y i₀).m.φ = (Y Z.i).m.φ ≫ mu.φ ∧ ν₂.φ ≫ (Y i₀).m0.toSABMap.φ = L.ν.φ ≫ T.m0.toSABMap.φ := by sorry
