-- Prove2me | Theorems.hex_56.hex_3e.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_exact1
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.exact1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:22.56323+00:00
-- url     : https://prove2.me/theorems/563e8576-a3f0-5742-9128-eae8d3e1df7d
-- title:
--   Exact Pf: exact1
-- statement:
--   The Exact Pf construction uses the exact1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L50-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L50-L76

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_a0.hex_f9.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExactPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd LateralTheory.CohomologicalPurity.Bd.ExactPf
variable {R : Type} [CommRing R] {A B D I : Cx R}

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.exact1 {i : A ⟶ B} {l r : B ⟶ D} (h : Good i l r I) (n : ℤ) :
    Function.Exact ((hpb l I n).comp (hpb r I n).ker.subtype) (hpb i I n) := by sorry
