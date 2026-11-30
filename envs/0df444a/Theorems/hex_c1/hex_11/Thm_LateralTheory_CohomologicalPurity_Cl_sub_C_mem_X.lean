-- Prove2me | Theorems.hex_c1.hex_11.Thm_LateralTheory_CohomologicalPurity_Cl_sub_C_mem_X
-- name    : LateralTheory.CohomologicalPurity.Cl.sub_C_mem_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:35:49.88894+00:00
-- url     : https://prove2.me/theorems/c1113f5a-09f0-5ac2-905d-8421671c013d
-- title:
--   Cl: sub C mem X
-- statement:
--   The Cl construction uses the sub C mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanRingPf.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafVanRingPf.lean#L8-L19

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_35.hex_0b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafVanRingPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.sub_C_mem_X {σ R : Type} [CommRing R] (f : MvPolynomial σ R) :
    f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ R)) := by sorry
