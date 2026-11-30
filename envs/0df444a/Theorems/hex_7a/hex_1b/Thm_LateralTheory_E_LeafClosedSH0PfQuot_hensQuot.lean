-- Prove2me | Theorems.hex_7a.hex_1b.Thm_LateralTheory_E_LeafClosedSH0PfQuot_hensQuot
-- name    : LateralTheory.E.LeafClosedSH0PfQuot.hensQuot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:22.277387+00:00
-- url     : https://prove2.me/theorems/7a1b80e9-9251-5ed3-9ec9-24b9ff0bb1f8
-- title:
--   Leaf Closed SH0 Pf Quot: hens Quot
-- statement:
--   The Leaf Closed SH0 Pf Quot construction uses the hens Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensQuot.lean#L9-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensQuot.lean#L9-L32

import Definitions.hex_07.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_A9OfA0A1EigenbasisA6
import Definitions.hex_9d.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_HensQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSH0PfQuot
open LateralTheory.E.E4 LateralTheory.E.LeafClosedSH0Pf

theorem LateralTheory.E.LeafClosedSH0PfQuot.hensQuot {A C : Type} [CommRing A] [HenselianLocalRing A] [CommRing C] [IsLocalRing C] (g : A →+* C)
    (hg : Function.Surjective g) : HenselianLocalRing C := by sorry
