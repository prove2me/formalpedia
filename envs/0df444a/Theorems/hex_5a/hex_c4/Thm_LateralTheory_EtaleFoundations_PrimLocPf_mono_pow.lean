-- Prove2me | Theorems.hex_5a.hex_c4.Thm_LateralTheory_EtaleFoundations_PrimLocPf_mono_pow
-- name    : LateralTheory.EtaleFoundations.PrimLocPf.mono_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:27:14.086165+00:00
-- url     : https://prove2.me/theorems/5ac437ed-9a10-503b-9403-96652faa7e0d
-- title:
--   Prim Loc Pf: mono pow
-- statement:
--   The Prim Loc Pf construction uses the mono pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib.lean#L66-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib.lean#L66-L72

import Definitions.hex_44.hex_8c.Def_Development_EtaleCohomology_TateTwists_EtalePrimitiveRootsExistLocally
import Definitions.hex_c2.hex_e7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafSectionLocallyIffOfPresheafFacts
import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocPf

theorem LateralTheory.EtaleFoundations.PrimLocPf.mono_pow {U : Scheme.{0}} (x ζ : Γ(U, ⊤)) : ∀ (V W : Scheme.{0}) (g : V ⟶ U) (k : W ⟶ V),
    (∃ a : ℕ, g.appTop.hom x = g.appTop.hom ζ ^ a) →
    ∃ a : ℕ, (k ≫ g).appTop.hom x = (k ≫ g).appTop.hom ζ ^ a := by sorry
