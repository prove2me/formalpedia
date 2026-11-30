-- Prove2me | Theorems.hex_a0.hex_78.Thm_LateralTheory_E_LeafClosedSHPosPf_sepClosed_of_surj
-- name    : LateralTheory.E.LeafClosedSHPosPf.sepClosed_of_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:35.414163+00:00
-- url     : https://prove2.me/theorems/a0789448-c7af-4026-b7ed-2b656029242f
-- title:
--   Leaf Closed SHPos Pf: sep Closed of surj
-- statement:
--   The Leaf Closed SHPos Pf construction uses the sep Closed of surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedSHPosPf.lean#L32-L47

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_d3.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSHPosPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial IsLocalRing GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSHPosPf

theorem LateralTheory.E.LeafClosedSHPosPf.sepClosed_of_surj {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ] (hφ : Function.Surjective φ) [IsSepClosed (ResidueField A)] :
    IsSepClosed (ResidueField B) := by sorry
