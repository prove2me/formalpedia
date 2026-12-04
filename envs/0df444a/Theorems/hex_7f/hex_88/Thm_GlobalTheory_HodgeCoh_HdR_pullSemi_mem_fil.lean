-- Prove2me | Theorems.hex_7f.hex_88.Thm_GlobalTheory_HodgeCoh_HdR_pullSemi_mem_fil
-- name    : GlobalTheory.HodgeCoh.HdR.pullSemi_mem_fil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:16.157549+00:00
-- url     : https://prove2.me/theorems/7f882626-71f6-5fcc-b72a-f498a40a1949
-- title:
--   Hd R: pull Semi mem fil
-- statement:
--   The Hd R construction uses the pull Semi mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L178-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L178-L180

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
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

theorem GlobalTheory.HodgeCoh.HdR.pullSemi_mem_fil {φ : X' ⟶ X} (h : φ ≫ s = s' ≫ spMap σ) {p n : ℕ} {c : HdR s n}
    (hc : c ∈ HdR.fil s p n) : HdR.pullSemi h n c ∈ HdR.fil s' p n := by sorry
