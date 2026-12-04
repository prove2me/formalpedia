-- Prove2me | Theorems.hex_cb.hex_67.Thm_GlobalTheory_PMon_monV_eq_zero_iff_exists_crisIncl
-- name    : GlobalTheory.PMon.monV_eq_zero_iff_exists_crisIncl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:28:18.773236+00:00
-- url     : https://prove2.me/theorems/cb67d806-b453-5191-9259-ac4cb94289fd
-- title:
--   PMon: mon V eq zero iff exists cris Incl
-- statement:
--   The PMon construction uses the mon V eq zero iff exists cris Incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonVEqZeroIffExistsCrisIncl.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MonVEqZeroIffExistsCrisIncl.lean#L11-L12

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonVEqZeroIffExistsCrisIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.monV_eq_zero_iff_exists_crisIncl : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (z : V ⊗[ℚ_[l]] Bst P), monV P ℚ_[l] V z = 0 ↔ ∃ w, crisIncl P ℚ_[l] V w = z := by sorry
