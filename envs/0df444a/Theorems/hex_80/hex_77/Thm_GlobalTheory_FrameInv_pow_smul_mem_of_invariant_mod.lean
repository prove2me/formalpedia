-- Prove2me | Theorems.hex_80.hex_77.Thm_GlobalTheory_FrameInv_pow_smul_mem_of_invariant_mod
-- name    : GlobalTheory.FrameInv.pow_smul_mem_of_invariant_mod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:27:23.461169+00:00
-- url     : https://prove2.me/theorems/80775dc7-dcd0-5fc0-9580-2389f140fe06
-- title:
--   Frame Inv: pow smul mem of invariant mod
-- statement:
--   The Frame Inv construction uses the pow smul mem of invariant mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulMemOfTwistedInvariantModLattice.lean#L254-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrimePowSmulMemOfTwistedInvariantModLattice.lean#L254-L320

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_07.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBallStatement
import Definitions.hex_45.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Cyc
open GlobalTheory GlobalTheory.FrameInv
variable {l : ℕ} [Fact l.Prime] {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)}
  {χ : GQ l →* ℚ_[l]ˣ}
variable {r : ℕ} {U : GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)}
open scoped Matrix
variable {l : ℕ} [Fact l.Prime] {act : _root_.Formalism.BasicNotions.Loc.GQ l →* (PadicComplex l ≃+* PadicComplex l)}
  {χ : _root_.Formalism.BasicNotions.Loc.GQ l →* ℚ_[l]ˣ}
variable {r : ℕ} {U : _root_.Formalism.BasicNotions.Loc.GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)}

theorem GlobalTheory.FrameInv.pow_smul_mem_of_invariant_mod : ∀ (l : ℕ) [Fact l.Prime]
    (act : _root_.Formalism.BasicNotions.Loc.GQ l →* (PadicComplex l ≃+* PadicComplex l)) (χ : _root_.Formalism.BasicNotions.Loc.GQ l →* ℚ_[l]ˣ),
    _root_.GlobalTheory.Cyc.IsActC act → _root_.GlobalTheory.Cyc.IsCyc χ →
    ∀ (K : _root_.Formalism.BasicNotions.Loc.FinExt l), ∀ (m r : ℕ), _root_.GlobalTheory.Cyc.Lev l m →
    ∀ (U : _root_.Formalism.BasicNotions.Loc.GQ l → Matrix (Fin r) (Fin r) (PadicComplex l)) (g : _root_.Formalism.BasicNotions.Loc.GQ l),
    _root_.GlobalTheory.Cyc.Frame χ K m U g → ∀ J : Finset ℤ,
    _root_.GlobalTheory.Cyc.HTBasis act χ (_root_.GlobalTheory.Cyc.Gj K m) U (J : Set ℤ) →
    ∀ (i : ℤ), i ∉ J → ∀ M : AddSubgroup (Fin r → PadicComplex l),
    _root_.GlobalTheory.Cyc.ball l r ⊆ (M : Set _) →
    (∀ x ∈ M, (l : PadicComplex l) • x ∈ _root_.GlobalTheory.Cyc.ball l r) →
    ∀ y : Fin r → PadicComplex l,
    (∀ σ ∈ _root_.GlobalTheory.Cyc.Gj K m,
      _root_.GlobalTheory.Cyc.twAct act χ i U σ y - y ∈ M) →
    (l : PadicComplex l) ^ (2 + max 1 (∑ u ∈ J.erase i, (m + padicValInt l (u - i)))) • y ∈ M := by sorry
