-- Prove2me | Theorems.hex_7b.hex_1e.Thm_GlobalTheory_RamShift_exists_shifted_bump_shintani
-- name    : GlobalTheory.RamShift.exists_shifted_bump_shintani
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:49:38.990749+00:00
-- url     : https://prove2.me/theorems/7b1ea50e-56e7-5b86-8217-65e54a3ef414
-- title:
--   Ram Shift: exists shifted bump shintani
-- statement:
--   The Ram Shift construction uses the exists shifted bump shintani property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsShiftedVectorShintaniFormulaRamified.lean#L55-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsShiftedVectorShintaniFormulaRamified.lean#L55-L139

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Definitions.hex_7d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicWhittakerEquivariantBumpMirabolicStatement
import Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBumpStatement
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_09.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAutomorphicFormFixedOfLocallyIntegralFixedStatement
import Definitions.hex_0c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerMulTorusShiftAddEqSphericalProductStatement
import Definitions.hex_f9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSphericalWhittakerTorusElementNeZeroStatement
import Definitions.hex_28.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsShiftedVectorShintaniFormulaRamified
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_70.hex_d5.Thm_GlobalTheory_LeviConstTerm_IsBlockSL2Embedding_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW GroundTheory.Global.IdeleGroup Formalism.L2.Host Formalism.UG GlobalTheory.LFun
open scoped ENNReal nonZeroDivisors Classical
open GlobalTheory.RamShift

theorem GlobalTheory.RamShift.exists_shifted_bump_shintani : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (π : CuspSub E (m + 1)), π.IsUnitary → ∀ (α : {w : HeightOneSpectrum (𝓞 E) // w ∉ T} → Fin (m + 1) → ℂˣ),
    (∀ w, HasSatGL w.1 (π.locRep w.1) (Finset.univ.val.map (α w))) →
    ∀ (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), (w.adicCompletion E)ˣ), (∀ w, IsUnifV E w (ϖ w : w.adicCompletion E)) →
    ∃ F ∈ GlobalTheory.JSW.mspanR π, ∃ l₀ : GlobalTheory.CellDec.abelian₂ E (m + 1) T, (∀ w, l₀.1 w (Fin.last m) = 0) ∧
      (∃ U : Subgroup (GL (Fin (m + 1)) (Af E)), IsOpen (U : Set (GL (Fin (m + 1)) (Af E))) ∧
        ∀ u ∈ U, ∀ g, F (g * finGL E (m + 1) u) = F g) ∧
      (∀ k ∈ GlobalTheory.CellDec.US E (m + 1) T, GeneralLinearGroup.map (pInf E) k = 1 →
        (∀ w ∈ T, GlobalTheory.CellDec.compV E (m + 1) w k = 1) → ∀ g, F (g * k) = F g) ∧
      GlobalTheory.JSW.whit F (GlobalTheory.CellDec.tl (m + 1) ϖ l₀.1) ≠ 0 ∧
      (∃ C : Set (GA E (m + 1)), IsCompact C ∧ ∀ p ∈ GlobalTheory.JSW.mirS E T m,
        GlobalTheory.JSW.whit F (p * GlobalTheory.CellDec.tl (m + 1) ϖ l₀.1) ≠ 0 → ∃ u ∈ GlobalTheory.CellDec.NA E (m + 1), u * p ∈ C) ∧
      ∀ p ∈ GlobalTheory.JSW.mirS E T m, ∀ l : GlobalTheory.CellDec.abelian₂ E (m + 1) T, (∀ w, 0 ≤ l.1 w (Fin.last m)) →
        GlobalTheory.JSW.whit F (p * GlobalTheory.CellDec.tl (m + 1) ϖ (l₀.1 + l.1)) = GlobalTheory.JSW.whit F (p * GlobalTheory.CellDec.tl (m + 1) ϖ l₀.1) *
          ∏ w ∈ l.1.support, (if h : w ∈ T then 1 else
            GlobalTheory.RSCell.sphZ (Ideal.absNorm w.asIdeal) (fun i => ((α ⟨w, h⟩ i : ℂˣ) : ℂ)) (l.1 w)) := by sorry
