-- Prove2me | Theorems.hex_a4.hex_c7.Thm_GlobalTheory_PMon_linIndep_of_eigen_weights
-- name    : GlobalTheory.PMon.linIndep_of_eigen_weights
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:36.311625+00:00
-- url     : https://prove2.me/theorems/a4c7b594-11d3-5d78-a5af-c7b901c350d0
-- title:
--   PMon: lin Indep of eigen weights
-- statement:
--   The PMon construction uses the lin Indep of eigen weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentCyclotomicEigenvectorsWeights.lean#L21-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LinearIndependentCyclotomicEigenvectorsWeights.lean#L21-L112

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PowLtFirstRadius
import Definitions.hex_d6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsTwist
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_2f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentCyclotomicEigenvectorsWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.linIndep_of_eigen_weights : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (A : ↥(GK K) → Matrix n n ℂ_[l]) (ι : Type) [Fintype ι] (v : ι → n → ℂ_[l]) (w : ι → ℤ), (∀ (g : ↥(GK K)) j, (A g).mulVec (fun i => Formalism.Per.σC (g : GQ l) (v j i)) = algebraMap ℚ_[l] ℂ_[l] ((P.χQ (g : GQ l) ^ w j : ℚ_[l]ˣ) : ℚ_[l]) • v j) → (∀ (a : ℤ) (c : ι → Om l), (∀ j, c j ∈ K.1) → (∀ j, w j ≠ a → c j = 0) → ∑ j, (c j : ℂ_[l]) • v j = 0 → c = 0) → LinearIndependent ℂ_[l] v := by sorry
