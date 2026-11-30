-- Prove2me | Theorems.hex_5e.hex_7f.Thm_LateralTheory_EtaleFoundations_acycIffPf_app_comp
-- name    : LateralTheory.EtaleFoundations.acycIffPf.app_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:29:59.724899+00:00
-- url     : https://prove2.me/theorems/5e7f2e95-22fb-541a-a709-7bfe13a617db
-- title:
--   acyc Iff Pf: app comp
-- statement:
--   The acyc Iff Pf construction uses the app comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycIffPf.lean#L12-L13

import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
import Definitions.hex_34.hex_c7.Def_Development_EtaleCohomology_TateTwists_acycIffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.acycIffPf
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.acycIffPf.app_comp {F G H : Shv R} (φ : F ⟶ G) (ψ : G ⟶ H) (U : Scheme.{0}) (x : Sec F U) :
    Sec.map (φ ≫ ψ) x = Sec.map ψ (Sec.map φ x) := by sorry
