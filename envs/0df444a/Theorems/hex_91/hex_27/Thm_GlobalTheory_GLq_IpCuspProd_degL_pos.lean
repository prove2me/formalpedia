-- Prove2me | Theorems.hex_91.hex_27.Thm_GlobalTheory_GLq_IpCuspProd_degL_pos
-- name    : GlobalTheory.GLq.IpCuspProd.degL_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:07:19.04435+00:00
-- url     : https://prove2.me/theorems/912799a1-3e71-5ec2-990d-de63cae3ee12
-- title:
--   Ip Cusp Prod: deg L pos
-- statement:
--   The Ip Cusp Prod construction uses the deg L pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L67-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L67-L73

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_51.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubsetStatement
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_a7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvariStatement
import Definitions.hex_66.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterPairingHarishChandraCuspidalMackey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.IpCuspProd
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.IpCuspProd.degL_pos (L : List (Pc g)) (hne : L ≠ []) (hc : ∀ p ∈ L, IsCusp p.2) : 0 < degL L := by sorry
