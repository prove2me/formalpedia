-- Prove2me | Theorems.hex_64.hex_d4.Thm_GlobalTheory_HWL_Mat_sum_sum
-- name    : GlobalTheory.HWL.Mat.sum_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:33:33.562968+00:00
-- url     : https://prove2.me/theorems/64d4f82a-285e-553e-905c-64c5452493fa
-- title:
--   Mat: sum sum
-- statement:
--   The Mat construction uses the sum sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachLatticeMatricesGammaPhi.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWachLatticeMatricesGammaPhi.lean#L32-L36

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SandZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachLatticeMatricesGammaPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.HWL.Cmp
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Mat
variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] {N : Submodule A M} {r : ℕ}

theorem GlobalTheory.HWL.Mat.sum_sum (P C : Matrix (Fin r) (Fin r) A) (e : Fin r → M) (j : Fin r) :
    ∑ k, C k j • ∑ i, P i k • e i = ∑ i, (P * C) i j • e i := by sorry
