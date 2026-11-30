-- Prove2me | Theorems.hex_93.hex_c2.Thm_LateralTheory_CohomologicalPurity_TubeCut_SumCut_HKSumPf_comp_glue
-- name    : LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.comp_glue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:43:31.755656+00:00
-- url     : https://prove2.me/theorems/93c275a5-5159-46c5-8c41-c55c005a4a70
-- title:
--   HKSum Pf: comp glue
-- statement:
--   The HKSum Pf construction uses the comp glue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean#L31-L34

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
variable {L : Cx R} {n : ℤ}

theorem LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf.comp_glue (hc : IsColimit c) (y : ∀ a, Cochain (K a) L n) (a : A) :
    (Cochain.ofHom (c.inj a)).comp (glue hc y) (zero_add n) = y a := by sorry
