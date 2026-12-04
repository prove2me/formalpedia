-- Prove2me | Theorems.hex_9b.hex_db.Thm_GlobalTheory_Pst_mem_Dst_and_monV_eq_zero_iff
-- name    : GlobalTheory.Pst.mem_Dst_and_monV_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:22:57.413208+00:00
-- url     : https://prove2.me/theorems/9bdbb201-dab5-5cb1-8e8d-02393ce7244a
-- title:
--   Pst: mem Dst and mon V eq zero iff
-- statement:
--   The Pst construction uses the mem Dst and mon V eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonVEqZeroIffMemRangeCrisIncl.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonVEqZeroIffMemRangeCrisIncl.lean#L17-L29

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonVEqZeroIffMemRangeCrisIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst

theorem GlobalTheory.Pst.mem_Dst_and_monV_eq_zero_iff : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (V : Type) [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK K) V) (x : V ⊗[ℚ_[l]] Bst P), (x ∈ Dst P ρ ∧ monV P ↥LL.1 V x = 0) ↔ x ∈ (Dcris (P.PD K) ρ).map (crisIncl P ↥LL.1 V) := by sorry
