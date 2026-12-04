-- Prove2me | Theorems.hex_af.hex_3e.Thm_GlobalTheory_HodgeCoh_ptCoef_self
-- name    : GlobalTheory.HodgeCoh.ptCoef_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:46:10.440686+00:00
-- url     : https://prove2.me/theorems/af3e093b-ad0c-5f9b-915e-269ce7eadec5
-- title:
--   Hodge Coh: pt Coef self
-- statement:
--   The Hodge Coh construction uses the pt Coef self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/ToPtIdPtBijective.lean#L139-L140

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

theorem GlobalTheory.HodgeCoh.ptCoef_self : ptCoef (s := s) (F := OPt s) (σ := RingHom.id k) (fun T ↦ T.x) (fun T ↦ T.w)
    (fun _ _ a ↦ a.2) = CoefMap.id (OPt s) := by sorry
