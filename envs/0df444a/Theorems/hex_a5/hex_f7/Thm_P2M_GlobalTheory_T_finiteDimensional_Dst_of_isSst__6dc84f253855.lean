-- Prove2me | Theorems.hex_a5.hex_f7.Thm_P2M_GlobalTheory_T_finiteDimensional_Dst_of_isSst__6dc84f253855
-- name    : P2M_GlobalTheory_T_finiteDimensional_Dst_of_isSst__6dc84f253855
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:31:15.430008+00:00
-- url     : https://prove2.me/theorems/a5f707f6-605f-59e7-a539-d8c8b2491c4d
-- title:
--   P2 M Global Theory T finite Dimensional Dst of is Sst  6dc84f253855: P2 M Global Theory T finite Dimensional Dst of is Sst  6dc84f253855
-- statement:
--   The P2 M Global Theory T finite Dimensional Dst of is Sst  6dc84f253855 construction uses the P2 M Global Theory T finite Dimensional Dst of is Sst  6dc84f253855 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalDstOfIsSstStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteDimensionalDstOfIsSstStatement.lean#L8-L9

import Mathlib
import Definitions.hex_55.hex_31.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDstOfIsSst
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDimensionalDstOfIsSstStatement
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
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_finiteDimensional_Dst_of_isSst__6dc84f253855 : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] [FiniteDimensional ℚ_[l] V] (ρ : Representation ℚ_[l] ↥(GK K) V), IsSst P ρ → FiniteDimensional ℚ_[l] ↥(Dst P ρ) := by sorry

alias «GlobalTheory».«T».«finiteDimensional_Dst_of_isSst'» := P2M_GlobalTheory_T_finiteDimensional_Dst_of_isSst__6dc84f253855
