-- Prove2me | Theorems.hex_b4.hex_0b.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:35:20.00718+00:00
-- url     : https://prove2.me/theorems/b40b5058-594b-5e68-8712-d72d3d440187
-- title:
--   P2 M Global Theory HWL Cmp Open Disc subst   0ca4b0af7f8b: P2 M Global Theory HWL Cmp Open Disc subst   0ca4b0af7f8b
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc subst   0ca4b0af7f8b construction uses the P2 M Global Theory HWL Cmp Open Disc subst   0ca4b0af7f8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L158-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L158-L174

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Definitions.hex_0c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeffSubstLe
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocAinfUntiltEpsOneEqZeta
import Definitions.hex_e7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOpenDiscConvergentRingWithExpansions
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
set_option maxHeartbeats 1600000

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b {R : WSer Γ} (h : LevExp R) (g : Γ.Gam) (i : ZMod (Module.finrank ℚ_[l] ↥(K0 K)))
    (ζ : ↥LL.1) (j a : ℕ) (hζ : IsPrimitiveRoot ζ ((P.PD K).p ^ j))
    (hv : (j : WithTop ℚ) ≤ P.v LL (algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ g : ↥(OL LL)) - (a : ↥LL.1)))
    (f : LetA ↥LL.1 (Module.finrank ℚ_[l] ↥(K0 K))) (e : PowerSeries ↥LL.1) (hf : Conv (f i))
    (he : IsExp (ζ ^ a) (f i) e) :
    Conv (γL R g f i) ∧ IsExp ζ (γL R g f i)
      (PowerSeries.rescale (algebraMap ↥(OL LL) ↥LL.1 (Γ.χΓ g : ↥(OL LL))) e) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«subst_γ» := P2M_GlobalTheory_HWL_Cmp_OpenDisc_subst___0ca4b0af7f8b
