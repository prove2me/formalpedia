-- Prove2me | Theorems.hex_d6.hex_3f.Thm_GlobalTheory_HodgeCoh_HdR_pull_comp
-- name    : GlobalTheory.HodgeCoh.HdR.pull_comp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:51:03.803369+00:00
-- url     : https://prove2.me/theorems/d63fcc1c-216a-5943-be32-f8ceba3b8312
-- title:
--   Hd R: pull comp
-- statement:
--   The Hd R construction uses the pull comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L173-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L173-L176

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Theorems.hex_eb.hex_71.Thm_GlobalTheory_HodgeCoh_HypF_pull_comp
import Theorems.hex_e2.hex_f0.Thm_GlobalTheory_HodgeCoh_Hyp_pull_comp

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
open CategoryTheory AlgebraicGeometry KaehlerDifferential Opposite
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {k k' k'' : Type} [CommRing k] [CommRing k'] [CommRing k''] {X X' X'' : Scheme.{0}}
variable {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {s'' : X'' ⟶ Sp k''} {σ : k →+* k'} {τ : k' →+* k''}

theorem GlobalTheory.HodgeCoh.HdR.pull_comp {s' : X' ⟶ Sp k} {s'' : X'' ⟶ Sp k} {f : X' ⟶ X} {g : X'' ⟶ X'}
    (hf : f ≫ s = s') (hg : g ≫ s' = s'') (n : ℕ) (c : HdR s n) :
    HdR.pull (f := g ≫ f) (by rw [Category.assoc, hf, hg]) n c = HdR.pull hg n (HdR.pull hf n c) := by sorry
