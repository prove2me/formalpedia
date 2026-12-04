-- Prove2me | Theorems.hex_70.hex_f5.Thm_GlobalTheory_NL_AtZero_std_of_lower
-- name    : GlobalTheory.NL.AtZero.std_of_lower
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:03:22.506658+00:00
-- url     : https://prove2.me/theorems/70f541b6-55e9-5abc-94a7-afc4e9979af4
-- title:
--   At Zero: std of lower
-- statement:
--   The At Zero construction uses the std of lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeEqStdPowerSeriesAtZero.lean#L40-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLatticeEqStdPowerSeriesAtZero.lean#L40-L108

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_81.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLatticeStatement
import Definitions.hex_20.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeFullDescendsStatement
import Definitions.hex_94.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLeStatement
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_f0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicNormZpowSubOnePadicValInt
import Definitions.hex_cd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocLatV
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeEqStdPowerSeriesAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.AtZero
variable {L M ι : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.AtZero.std_of_lower (ex : ι → ℤ → M) (D : Submodule L M) (hD : ∀ x k, ex x k ∈ D) (m₀ : ℤ)
    (hs : ∀ x, ∀ k < m₀, ex x k = 0)
    (hlow : ∀ (S : Submodule L M) (k : ℤ), k ≠ 0 → (∀ y, ∀ j < k, ex y j ∈ S) → ∀ x, ex x k ∈ S)
    (hF : Full D (latSpan ex)) (hG : Graded (latSpan (LL := L) ex)) : Std D (latSpan ex) := by sorry
