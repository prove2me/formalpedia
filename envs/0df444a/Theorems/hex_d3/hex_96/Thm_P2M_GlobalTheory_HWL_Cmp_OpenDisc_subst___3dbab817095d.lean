-- Prove2me | Theorems.hex_d3.hex_96.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___3dbab817095d
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___3dbab817095d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:35:32.40514+00:00
-- url     : https://prove2.me/theorems/d396d94d-846e-59f3-a2f7-5e476f969f4f
-- title:
--   P2 M Global Theory HWL Cmp Open Disc subst   3dbab817095d: P2 M Global Theory HWL Cmp Open Disc subst   3dbab817095d
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc subst   3dbab817095d construction uses the P2 M Global Theory HWL Cmp Open Disc subst   3dbab817095d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L176-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L176-L191

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp GlobalTheory.HWL.Cmp.OpenDisc
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {n : ℕ}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___3dbab817095d {R : WSer Γ} (h : LevExp R) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K)))
    (ζ : ↥LL.1) (hζ : ∃ j : ℕ, IsPrimitiveRoot ζ ((P.PD K).p ^ j))
    (f : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) (e : PowerSeries ↥LL.1) (hf : Conv (f (i - 1)))
    (he : IsExp (ζ ^ (P.PD K).p) (f (i - 1)) e) :
    Conv (φL ↥LL.1 _ (P.PD K).p f i) ∧ IsExp ζ (φL ↥LL.1 _ (P.PD K).p f i)
      (PowerSeries.rescale ((P.PD K).p : ↥LL.1) e) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«subst_φ» := P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___3dbab817095d
