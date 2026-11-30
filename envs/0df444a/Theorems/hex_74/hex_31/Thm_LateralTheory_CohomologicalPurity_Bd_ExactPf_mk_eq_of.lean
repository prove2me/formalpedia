-- Prove2me | Theorems.hex_74.hex_31.Thm_LateralTheory_CohomologicalPurity_Bd_ExactPf_mk_eq_of
-- name    : LateralTheory.CohomologicalPurity.Bd.ExactPf.mk_eq_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:21.054749+00:00
-- url     : https://prove2.me/theorems/74310ced-b598-5fad-89c2-c89bf04a155e
-- title:
--   Exact Pf: mk eq of
-- statement:
--   The Exact Pf construction uses the mk eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExactPf.lean#L37-L40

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

theorem LateralTheory.CohomologicalPurity.Bd.ExactPf.mk_eq_of {K L : Cx R} {n : ℤ} (m : ℤ) (hm : m + 1 = n) (x y : Cocycle K L n) (e : Cochain K L m)
    (he : x.1 - y.1 = δ m n e) : CohomologyClass.mk x = CohomologyClass.mk y := by sorry
