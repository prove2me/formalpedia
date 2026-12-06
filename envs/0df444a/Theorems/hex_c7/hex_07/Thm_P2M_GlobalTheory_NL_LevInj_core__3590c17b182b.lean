-- Prove2me | Theorems.hex_c7.hex_07.Thm_P2M_GlobalTheory_NL_LevInj_core__3590c17b182b
-- name    : P2M_GlobalTheory_NL_LevInj_core__3590c17b182b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:54.612252+00:00
-- url     : https://prove2.me/theorems/c7076a64-cb08-587c-955b-4fd8576db657
-- title:
--   P2 M Global Theory NL Lev Inj core  3590c17b182b: P2 M Global Theory NL Lev Inj core  3590c17b182b
-- statement:
--   The P2 M Global Theory NL Lev Inj core  3590c17b182b construction uses the P2 M Global Theory NL Lev Inj core  3590c17b182b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L187-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionBasisDivisibility.lean#L187-L204

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.LevInj
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem P2M_GlobalTheory_NL_LevInj_core__3590c17b182b {A N : Type} [CommRing A] [AddCommGroup N] [Module A N]
    (lev : A →+* PowerSeries L) (ex : N →+ (ℤ → M)) (hb : ∀ x, ∃ m : ℤ, ∀ k < m, ex x k = 0)
    (hsm : ∀ a x, ex (a • x) = conv (lev a) (ex x))
    (D : Submodule L M) (hF : Full D (latSpan ex)) (r : ℕ) (hr : r ≤ Module.finrank L D)
    (nb : Module.Basis (Fin r) A N) :
    (∀ e : Fin r → PowerSeries L, ∑ j, conv (e j) (ex (nb j)) = 0 → e = 0) ∧
    (∀ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∃ e : Fin r → PowerSeries L, f = ∑ j, conv (e j) (ex (nb j))) ∧
    ∀ (y : N) (k : ℕ), (∃ f ∈ (latSpan ex : Submodule L (ℤ → M)), ∀ j : ℤ, ex y j = f (j - k)) ↔
      ∀ j, nb.repr y j ∈ (Ideal.span {(PowerSeries.X : PowerSeries L) ^ k}).comap lev := by sorry

alias «GlobalTheory».«NL».«LevInj».«core'» := P2M_GlobalTheory_NL_LevInj_core__3590c17b182b
