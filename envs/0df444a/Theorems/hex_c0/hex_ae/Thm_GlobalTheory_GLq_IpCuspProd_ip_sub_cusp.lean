-- Prove2me | Theorems.hex_c0.hex_ae.Thm_GlobalTheory_GLq_IpCuspProd_ip_sub_cusp
-- name    : GlobalTheory.GLq.IpCuspProd.ip_sub_cusp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:28:30.12907+00:00
-- url     : https://prove2.me/theorems/c0ae9f3c-f4d4-50d3-b9e1-05d7149eb230
-- title:
--   Ip Cusp Prod: ip sub cusp
-- statement:
--   The Ip Cusp Prod construction uses the ip sub cusp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L150-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CharacterPairingHarishChandraCuspidalMackey.lean#L150-L176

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

theorem GlobalTheory.GLq.IpCuspProd.ip_sub_cusp (L : List (Pc g)) (hc : ∀ p ∈ L, IsCusp p.2) (a : ℕ) (ψ : Gn g a → ℂ) (hψ : IsCusp ψ)
    (I : Finset (Fin L.length)) (hI : ∑ i ∈ I, (L.get i).1 = a) :
    ip (hcL ((I.sort (· ≤ ·)).map L.get) a) ψ = if ∃ i, I = {i} ∧ L.get i = ⟨a, ψ⟩ then 1 else 0 := by sorry
