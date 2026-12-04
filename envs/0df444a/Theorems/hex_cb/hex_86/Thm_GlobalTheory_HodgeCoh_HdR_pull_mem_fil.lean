-- Prove2me | Theorems.hex_cb.hex_86.Thm_GlobalTheory_HodgeCoh_HdR_pull_mem_fil
-- name    : GlobalTheory.HodgeCoh.HdR.pull_mem_fil
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:11.019709+00:00
-- url     : https://prove2.me/theorems/cb868161-be6a-51d3-a606-5907830e3f73
-- title:
--   Hd R: pull mem fil
-- statement:
--   The Hd R construction uses the pull mem fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L182-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L182-L184

import Mathlib
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Theorems.hex_b9.hex_81.Thm_GlobalTheory_HodgeCoh_Hyp_pull_mem_fil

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

theorem GlobalTheory.HodgeCoh.HdR.pull_mem_fil {s' : X' ⟶ Sp k} {f : X' ⟶ X} (hf : f ≫ s = s') {p n : ℕ} {c : HdR s n}
    (hc : c ∈ HdR.fil s p n) : HdR.pull hf n c ∈ HdR.fil s' p n := by sorry
