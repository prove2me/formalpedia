-- Prove2me | Theorems.hex_c6.hex_08.Thm_P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0
-- name    : P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:35:00.614138+00:00
-- url     : https://prove2.me/theorems/c6081677-7031-5487-9422-367a04eb4471
-- title:
--   P2 M Global Theory HWL Cmp Open Disc   mem 0e946f350aa0: P2 M Global Theory HWL Cmp Open Disc   mem 0e946f350aa0
-- statement:
--   The P2 M Global Theory HWL Cmp Open Disc   mem 0e946f350aa0 construction uses the P2 M Global Theory HWL Cmp Open Disc   mem 0e946f350aa0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L193-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOpenDiscConvergentRingWithExpansions.lean#L193-L199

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

theorem P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0 {R : WSer Γ} (h : LevExp R) (g : Γ.Gam) :
    ∀ a ∈ convAlg LL (Module.finrank ℚ_[l] ↥(K0 K)), γL R g a ∈ convAlg LL (Module.finrank ℚ_[l] ↥(K0 K)) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«OpenDisc».«γ_mem» := P2M_GlobalTheory_HWL_Cmp_OpenDisc___mem_0e946f350aa0
