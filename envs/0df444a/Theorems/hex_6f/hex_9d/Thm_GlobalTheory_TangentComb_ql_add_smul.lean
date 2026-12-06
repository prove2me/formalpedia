-- Prove2me | Theorems.hex_6f.hex_9d.Thm_GlobalTheory_TangentComb_ql_add_smul
-- name    : GlobalTheory.TangentComb.ql_add_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:58:18.617518+00:00
-- url     : https://prove2.me/theorems/6f9d6921-2926-5777-84d5-1ff7b6fc5892
-- title:
--   Tangent Comb: ql add smul
-- statement:
--   The Tangent Comb construction uses the ql add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorQuasiLogarithmOfCongruentCombinatio.lean#L22-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentVectorQuasiLogarithmOfCongruentCombinatio.lean#L22-L38

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_b8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegersStatement
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorQuasiLogarithmOfCongruentCombinatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.TangentComb

theorem GlobalTheory.TangentComb.ql_add_smul {O Q : Type} [CommRing O] [CommRing Q] [Algebra O Q] {d : ℕ}
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O} (hμ : ∀ i, constantCoeff (μ i) = 0)
    {f g : MvPowerSeries (Fin d) Q} (hf : QL μ ⊤ f) (hg : QL μ ⊤ g) (a : O) :
    QL μ ⊤ (f + algebraMap O Q a • g) := by sorry
