-- Prove2me | Theorems.hex_99.hex_37.Thm_GlobalTheory_GLq_IpCuspProd_ip_sum_left
-- name    : GlobalTheory.GLq.IpCuspProd.ip_sum_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:36.576928+00:00
-- url     : https://prove2.me/theorems/99370702-dd87-50c0-afd8-e02abac49a47
-- title:
--   Ip Cusp Prod: ip sum left
-- statement:
--   The Ip Cusp Prod construction uses the ip sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L33-L37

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

theorem GlobalTheory.GLq.IpCuspProd.ip_sum_left {G ι : Type} [Group G] [Fintype G] (S : Finset ι) (f : ι → G → ℂ) (β : G → ℂ) :
    ip (fun x => ∑ i ∈ S, f i x) β = ∑ i ∈ S, ip (f i) β := by sorry
