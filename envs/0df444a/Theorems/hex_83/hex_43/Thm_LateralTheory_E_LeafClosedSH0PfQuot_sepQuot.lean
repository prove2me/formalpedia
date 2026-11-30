-- Prove2me | Theorems.hex_83.hex_43.Thm_LateralTheory_E_LeafClosedSH0PfQuot_sepQuot
-- name    : LateralTheory.E.LeafClosedSH0PfQuot.sepQuot
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:00:22.396495+00:00
-- url     : https://prove2.me/theorems/83430cc8-2feb-5219-b5d1-518ea9603866
-- title:
--   Leaf Closed SH0 Pf Quot: sep Quot
-- statement:
--   The Leaf Closed SH0 Pf Quot construction uses the sep Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensQuot.lean#L34-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HensQuot.lean#L34-L51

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

theorem LateralTheory.E.LeafClosedSH0PfQuot.sepQuot {A C : Type} [CommRing A] [IsLocalRing A] [CommRing C] [IsLocalRing C] (g : A →+* C)
    (hg : Function.Surjective g) [IsLocalHom g] [IsSepClosed (ResidueField A)] : IsSepClosed (ResidueField C) := by sorry
