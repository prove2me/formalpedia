-- Prove2me | Theorems.hex_4e.hex_6e.Thm_GlobalTheory_UnitLemma_Orbit_finrank_cut
-- name    : GlobalTheory.UnitLemma.Orbit.finrank_cut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:17:33.173056+00:00
-- url     : https://prove2.me/theorems/4e6ed3e0-cd3c-579e-8159-b9a14492d169
-- title:
--   Orbit: finrank cut
-- statement:
--   The Orbit construction uses the finrank cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaUnitaryGroupOddResidueOfLie.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnitLemmaUnitaryGroupOddResidueOfLie.lean#L53-L58

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_ac.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KappaSumZeroAndStableSumMulZeroOfNotIntegralStatement
import Definitions.hex_b7.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgIdentityProdOfUnitResultantStatement
import Definitions.hex_ba.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentityStatement
import Definitions.hex_01.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaLocalOddResidueOfLieAlgebraStatement
import Definitions.hex_4d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitLemmaUnitaryGroupOddResidueOfLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit
open GlobalTheory.UnitLemma Polynomial
variable {K : UQ}

theorem GlobalTheory.UnitLemma.Orbit.finrank_cut (B : InvAlg K) {e : B.A} (hi : IsIdempotentElem e) (he : B.σ e = e) :
    Module.finrank K.E B.A = Module.finrank K.E (cut B e he).A +
      Module.finrank K.E (cut B (1 - e) (one_sub_fixed B he)).A := by sorry
