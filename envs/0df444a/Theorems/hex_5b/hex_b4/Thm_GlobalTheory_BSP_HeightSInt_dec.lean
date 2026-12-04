-- Prove2me | Theorems.hex_5b.hex_b4.Thm_GlobalTheory_BSP_HeightSInt_dec
-- name    : GlobalTheory.BSP.HeightSInt.dec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:01.133834+00:00
-- url     : https://prove2.me/theorems/5bb47e7a-88b2-5f9f-952d-2e32271277f7
-- title:
--   Height SInt: dec
-- statement:
--   The Height SInt construction uses the dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralWittElementOfEvaluation.lean#L30-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralWittElementOfEvaluation.lean#L30-L61

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_bb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralWittElementOfEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightSInt
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem GlobalTheory.BSP.HeightSInt.dec {a : ℕ} [NeZero a] (s : (Wq l a)⟦X⟧) :
    (∃ s', s = (l : (Wq l a)⟦X⟧) * s') ∨
      ∃ (j : ℕ) (t s' : (Wq l a)⟦X⟧), IsUnit t ∧ s = X ^ j * t + (l : (Wq l a)⟦X⟧) * s' := by sorry
