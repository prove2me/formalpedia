-- Prove2me | Theorems.hex_65.hex_93.Thm_LateralTheory_E_LeafFibreFieldPf_gen_top
-- name    : LateralTheory.E.LeafFibreFieldPf.gen_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:46:02.375147+00:00
-- url     : https://prove2.me/theorems/6593c433-2ff2-588f-a535-57ae993e0172
-- title:
--   Leaf Fibre Field Pf: gen top
-- statement:
--   The Leaf Fibre Field Pf construction uses the gen top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFibreFieldPf.lean#L96-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafFibreFieldPf.lean#L96-L113

import Definitions.hex_55.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_LeafCurveVCut
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_a1.hex_d8.Def_Development_EtaleCohomology_EtaleSheaves_LeafFibreFieldPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafFibreFieldPf

theorem LateralTheory.E.LeafFibreFieldPf.gen_top (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ S : Finset (FractionRing A), IntermediateField.adjoin k (S : Set (FractionRing A)) = ⊤ := by sorry
