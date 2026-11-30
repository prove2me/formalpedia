-- Prove2me | Theorems.hex_c9.hex_80.Thm_LateralTheory_E_LeafDiscPf_retr
-- name    : LateralTheory.E.LeafDiscPf.retr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:08:36.656907+00:00
-- url     : https://prove2.me/theorems/c9803ac0-73a5-53b2-967d-278d6bfd90f5
-- title:
--   Leaf Disc Pf: retr
-- statement:
--   The Leaf Disc Pf construction uses the retr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDiscPf.lean#L55-L57

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_b8.hex_e2.Def_Development_EtaleCohomology_EtaleSheaves_LeafDiscPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC HomologicalComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.LeafDiscPf
variable (R : Type) [CommRing R]

theorem LateralTheory.E.LeafDiscPf.retr (P : PSh) : ι R P ≫ π R P = 𝟙 _ := by sorry
