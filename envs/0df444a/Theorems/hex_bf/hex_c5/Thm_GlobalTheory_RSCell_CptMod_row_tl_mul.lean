-- Prove2me | Theorems.hex_bf.hex_c5.Thm_GlobalTheory_RSCell_CptMod_row_tl_mul
-- name    : GlobalTheory.RSCell.CptMod.row_tl_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:39:17.643389+00:00
-- url     : https://prove2.me/theorems/bfc5b288-0c86-570f-837c-4b2d702be568
-- title:
--   Cpt Mod: row tl mul
-- statement:
--   The Cpt Mod construction uses the row tl mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellDecompositionLatticeIntegralUnfolding.lean#L72-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CellDecompositionLatticeIntegralUnfolding.lean#L72-L80

import Mathlib
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaDecompositionOffFinset
import Definitions.hex_75.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicIwasawaCellsDisjointOffFinset
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_0f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellDecompositionLatticeIntegralUnfolding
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
noncomputable section
open GlobalTheory GlobalTheory.RSCell GlobalTheory.RSCell.CptMod
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.RSCell.CptMod.row_tl_mul {n : ℕ} (ϖ : ∀ v : HeightOneSpectrum (𝓞 E), (v.adicCompletion E)ˣ)
    (l : HeightOneSpectrum (𝓞 E) →₀ (Fin n → ℤ)) {i : Fin n} (hl : ∀ w, l w i = 0) (g : GA E n) :
    ((GlobalTheory.CellDec.tl n ϖ l * g : GA E n) : Matrix (Fin n) (Fin n) (Ad E)) i = (g : Matrix (Fin n) (Fin n) (Ad E)) i := by sorry
