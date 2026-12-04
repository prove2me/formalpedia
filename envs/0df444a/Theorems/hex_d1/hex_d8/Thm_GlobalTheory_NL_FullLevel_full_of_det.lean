-- Prove2me | Theorems.hex_d1.hex_d8.Thm_GlobalTheory_NL_FullLevel_full_of_det
-- name    : GlobalTheory.NL.FullLevel.full_of_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T15:40:38.144372+00:00
-- url     : https://prove2.me/theorems/d1d870e3-fc82-5150-84c8-18151bed2962
-- title:
--   Full Level: full of det
-- statement:
--   The Full Level construction uses the full of det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L38-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachExpansionsSpanFullLattice.lean#L38-L79

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_7a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowerSeriesEvaluation
import Definitions.hex_6a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachImageDeRhamPlusComponentLevelStatement
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionsSpanFullLattice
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
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FullLevel
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]

theorem GlobalTheory.NL.FullLevel.full_of_det {ι : Type} (D : Submodule L M) {r : ℕ} (d : Module.Basis (Fin r) L D)
    (ex : ι → ℤ → M) (x : Fin r → ι) (w : ℕ) (U : Matrix (Fin r) (Fin r) (PowerSeries L))
    (h0 : ∀ j (k : ℤ), k < -(w : ℤ) → ex (x j) k = 0)
    (hU : ∀ j (n : ℕ), ex (x j) ((n : ℤ) - w) = ∑ a, PowerSeries.coeff n (U a j) • (d a : M))
    (hdet : U.det ≠ 0) : Full D (latSpan ex) := by sorry
