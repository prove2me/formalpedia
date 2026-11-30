-- Prove2me | Theorems.hex_49.hex_91.Thm_LateralTheory_EtaleFoundations_units_map_appTop_comp
-- name    : LateralTheory.EtaleFoundations.units_map_appTop_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:31.877823+00:00
-- url     : https://prove2.me/theorems/49913454-da33-54c7-b819-0a5910a63859
-- title:
--   Etale Foundations: units map app Top comp
-- statement:
--   The Etale Foundations construction uses the units map app Top comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumPowCocPf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumPowCocPf.lean#L21-L24

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_48.hex_10.Def_Development_EtaleCohomology_TateTwists_KumPowCocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.units_map_appTop_comp {V U X : Scheme.{0}} (g : V ⟶ U) (x : U ⟶ X) (u : (Γ(X, ⊤))ˣ) :
    Units.map g.appTop.hom.toMonoidHom (Units.map x.appTop.hom.toMonoidHom u) =
      Units.map (g ≫ x).appTop.hom.toMonoidHom u := by sorry
