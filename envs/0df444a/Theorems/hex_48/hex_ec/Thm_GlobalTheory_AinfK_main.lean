-- Prove2me | Theorems.hex_48.hex_ec.Thm_GlobalTheory_AinfK_main
-- name    : GlobalTheory.AinfK.main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:32:42.498705+00:00
-- url     : https://prove2.me/theorems/48ecb546-849a-5f7b-a94b-52525b461dad
-- title:
--   Ainf K: main
-- statement:
--   The Ainf K construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L566-L595
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfInAMul.lean#L566-L595

import Mathlib
import Definitions.hex_69.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowEqOfRoot
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c2.hex_80.Thm_GlobalTheory_Cyc_IoMap_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_33.hex_c0.Thm_GlobalTheory_HWL_TensorWitt_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_d4.hex_d2.Thm_GlobalTheory_Per_AinfComplete_main
import Theorems.hex_6a.hex_22.Thm_GlobalTheory_WittTensorFixed_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.BKReal GlobalTheory.Prism IsLocalRing Formalism.BasicNotions.Examples₂.LB
open scoped Formalism.Per TensorProduct
open GlobalTheory GlobalTheory.AinfK
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}

theorem GlobalTheory.AinfK.main : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l),
    Nat.card (ResidueField ↥(OL K)) = l ^ Module.finrank ℚ_[l] ↥(K0 K) ∧
    IsDomain (AK K) ∧ Module.Free (Ainf l) (AK K) ∧
    Module.finrank (Ainf l) (AK K) = Module.finrank ↥(K0 K) ↥K.1 ∧
    (∀ ϖ : OCb l, ¬ IsUnit ϖ →
      IsAdicComplete (Ideal.span {(l : AK K), inA K (WittVector.teichmuller l ϖ)}) (AK K)) ∧
    (∀ a, frobq K (inA K a) = inA K ((⇑(Per.φA l))^[Module.finrank ℚ_[l] ↥(K0 K)] a)) ∧
    Function.Bijective (frobq K) ∧
    (∀ (g : ↥(GK K)) a, gal K g (inA K a) = inA K (Per.σA (g : GQ l) a)) ∧
    (∀ (g : ↥(GK K)) x, gal K g (frobq K x) = frobq K (gal K g x)) ∧
    (∀ a, thetaK K (inA K a) = Per.θ l a) ∧ (∀ c, thetaK K (inO K c) = intToOC K c) ∧
    Function.Surjective (thetaK K) ∧
    (∀ (g : ↥(GK K)) x, thetaK K (gal K g x) = Per.σO (g : GQ l) (thetaK K x)) ∧
    (∀ a, red K (inA K a) = a.coeff 0) ∧ Function.Surjective (red K) ∧
    (∀ (g : ↥(GK K)) x, red K (gal K g x) = Per.σF (g : GQ l) (red K x)) ∧
    (∀ x, red K (frobq K x) = red K x ^ l ^ Module.finrank ℚ_[l] ↥(K0 K)) ∧
    (∃ π : ↥(OL K), Irreducible π) ∧
    ∀ π : ↥(OL K), Irreducible π →
      (∀ ϖ : OCb l, ¬ IsUnit ϖ →
        IsAdicComplete (Ideal.span {inO K π, inA K (WittVector.teichmuller l ϖ)}) (AK K)) ∧
      RingHom.ker (red K) = Ideal.span {inO K π} ∧ (∃ p : OCb l, p.untilt = intToOC K π) ∧
      ∀ p : OCb l, p.untilt = intToOC K π →
        RingHom.ker (thetaK K) = Ideal.span {inA K (WittVector.teichmuller l p) - inO K π} := by sorry
