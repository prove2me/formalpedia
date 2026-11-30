-- Prove2me | Theorems.hex_70.hex_d1.Thm_LateralTheory_E_LeafRepVanishPf_LeafRepVanish_of
-- name    : LateralTheory.E.LeafRepVanishPf.LeafRepVanish_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:51:07.933129+00:00
-- url     : https://prove2.me/theorems/70d1e1ca-8d87-5f40-8362-5078cbdb923f
-- title:
--   Leaf Rep Vanish Pf: Leaf Rep Vanish of
-- statement:
--   The Leaf Rep Vanish Pf construction uses the Leaf Rep Vanish of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L57-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRepVanishPf.lean#L57-L86

import Definitions.hex_88.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_LeafSupport
import Definitions.hex_51.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_LeafRepVanishPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafRepVanishPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafRepVanishPf.LeafRepVanish_of : LateralTheory.E.LeafA6suppPf.LeafRepVanish := by sorry
