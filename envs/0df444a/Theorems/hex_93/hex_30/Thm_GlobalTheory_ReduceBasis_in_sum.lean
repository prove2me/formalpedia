-- Prove2me | Theorems.hex_93.hex_30.Thm_GlobalTheory_ReduceBasis_in_sum
-- name    : GlobalTheory.ReduceBasis.in_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T04:12:10.261075+00:00
-- url     : https://prove2.me/theorems/9330dd4c-a41c-5cee-8b4b-171ad9da39b8
-- title:
--   Reduce Basis: in sum
-- statement:
--   The Reduce Basis construction uses the in sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiLogarithmBasisReductionThickening.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsQuasiLogarithmBasisReductionThickening.lean#L31-L36

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmBasisLiftPdThickening
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDualStatement
import Definitions.hex_4d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFreePDThickeningFrameValuationIntegers
import Definitions.hex_7d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfSquareZeroFrameReflTransGenCyclicChain
import Definitions.hex_fa.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsQuasiLogarithmBasisReductionThickening
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f3.hex_76.Thm_GlobalTheory_InvSolve_in_sum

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
noncomputable section
open GlobalTheory GlobalTheory.ReduceBasis
variable {B Q : Type} [CommRing B] [CommRing Q] [Algebra B Q] {σ : Type}

theorem GlobalTheory.ReduceBasis.in_sum {ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ Q)
    (hf : ∀ i, In (⊤ : Ideal B) (f i)) : In (⊤ : Ideal B) (∑ i ∈ s, f i) := by sorry
