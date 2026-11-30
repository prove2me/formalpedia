-- Prove2me | Theorems.hex_4c.hex_b3.Thm_GlobalTheory_KZ_HeckeComm_sum_swap
-- name    : GlobalTheory.KZ.HeckeComm.sum_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:35:52.389244+00:00
-- url     : https://prove2.me/theorems/4cb37a32-b8cb-5717-9905-f8a6f63b8410
-- title:
--   Hecke Comm: sum swap
-- statement:
--   The Hecke Comm construction uses the sum swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerBAdmissibleHeckeCommute.lean#L144-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModularTowerBAdmissibleHeckeCommute.lean#L144-L180

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.HeckeComm.sum_swap (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (p1 p2 : ℕ) (hp1 : 0 < p1) (hp2 : 0 < p2) (hcop : IsCoprime (p1 : ℤ) (p2 : ℤ))
    (r1 : ι → M₂) (r2 : κ → M₂) (hd1 : ∀ i, (r1 i).det = p1) (hd2 : ∀ k, (r2 k).det = p2)
    (hP1 : ∀ i, PP N l (r1 i)) (hP2 : ∀ k, PP N l (r2 k))
    (dis1 : ∀ i i' (h : SL(2, ℤ)), (h : M₂) * r1 i = r1 i' → i = i')
    (dis2 : ∀ k k' (h : SL(2, ℤ)), (h : M₂) * r2 k = r2 k' → k = k')
    (com1 : ∀ m : M₂, m.det = p1 → PP N l m → ∃ i, ∃ g : SL(2, ℤ), g ∈ Gam N l ∧ m = (g : M₂) * r1 i)
    (rf2 : ∀ m : M₂, (p2 : ℤ) ∣ m.det → PP N l m → ∃ k, ∃ y : M₂, m = y * r2 k)
    (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    ∑ i, ∑ k, X.act l (r2 k * r1 i) b = ∑ i, ∑ k, X.act l (r1 i * r2 k) b := by sorry
