-- Prove2me | Theorems.hex_c5.hex_c1.Thm_GlobalTheory_NL_KillLevels_step
-- name    : GlobalTheory.NL.KillLevels.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:23:44.782936+00:00
-- url     : https://prove2.me/theorems/c5c15a2a-5a68-5dc7-a7ff-a65d9986bfda
-- title:
--   Kill Levels: step
-- statement:
--   The Kill Levels construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L228-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ProdGammaSubJumpUnitsAnnihilatesQuotient.lean#L228-L270

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqFiltrationSumAtLevel
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_8a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibility
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
import Definitions.hex_d1.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemWachNIffExpansionStatement
import Definitions.hex_7f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachNInvQPowGammaStableStatement
import Definitions.hex_60.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowerSeriesTwistedScalingTriangularLaurentStatement
import Definitions.hex_92.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdGammaSubJumpUnitsAnnihilatesQuotient
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_74.hex_f2.Thm_GlobalTheory_FrobInt_step
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.KillLevels
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {H : LocHW l P} {F : LocFon l P AI H}
  {K : FinExt l} {s : ℕ} {LL : FinExt l}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.NL.KillLevels.step (C : LocCmpT l P AI H F) (h : Good K s LL) (T : Lt K LL) (i : Let K) (ζ : ↥LL.1)
    (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1) (y : ℕ) (w : PowerSeries ↥LL.1)
    (hw0 : PowerSeries.constantCoeff w = algebraMap ↥(OL LL) ↥LL.1
      ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ (-(y : ℤ)))
    (hγN : ∀ z : (H.W K s LL h).DD T, (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T →
      (H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z ∈ (H.W K s LL h).N T)
    (hw : ∀ (z : (H.W K s LL h).DD T) (hz : (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T)
      (hγ : (H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z ∈ (H.W K s LL h).N T) (j : ℤ),
      ex C h T i ζ ⟨(H.W K s LL h).Q ^ y • (H.W K s LL h).γ T z, hγ⟩ j =
        conv w (fun m => algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ m •
          ex C h T i ζ ⟨(H.W K s LL h).Q ^ y • z, hz⟩ m) j)
    (hE : ∀ z : (H.W K s LL h).DD T, (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T →
      ∀ j, Ex C h T i ζ y z j ∈ SubF H h T i τ j)
    (d : ↥(OL LL)) (z : (H.W K s LL h).DD T) (k : ℤ) (hz : (H.W K s LL h).Q ^ y • z ∈ (H.W K s LL h).N T)
    (hk : ∀ j < k, Ex C h T i ζ y z j ∈ SubF H h T i τ (j - y)) :
    (∀ j < k, Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) j ∈ SubF H h T i τ (j - y)) ∧
      (algebraMap ↥(OL LL) ↥LL.1 d =
          algebraMap ↥(OL LL) ↥LL.1 ((H.W K s LL h).χΓ (H.W K s LL h).gam : ↥(OL LL)) ^ (k - y) →
        Ex C h T i ζ y ((H.W K s LL h).γ T z - d • z) k ∈ SubF H h T i τ (k - y)) := by sorry
