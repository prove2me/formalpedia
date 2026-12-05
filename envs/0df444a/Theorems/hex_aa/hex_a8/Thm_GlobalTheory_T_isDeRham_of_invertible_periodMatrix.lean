-- Prove2me | Theorems.hex_aa.hex_a8.Thm_GlobalTheory_T_isDeRham_of_invertible_periodMatrix
-- name    : GlobalTheory.T.isDeRham_of_invertible_periodMatrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:36:10.914597+00:00
-- url     : https://prove2.me/theorems/aaa8be9d-2b33-5ac1-a1ef-3f9f475b64b7
-- title:
--   T: is De Rham of invertible period Matrix
-- statement:
--   The T construction uses the is De Rham of invertible period Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfInvertiblePeriodMatrixStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsDeRhamOfInvertiblePeriodMatrixStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ac.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfInvertiblePeriodMatrix
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfInvertiblePeriodMatrixStatement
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

theorem GlobalTheory.T.isDeRham_of_invertible_periodMatrix : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (n : Type) [Fintype n] [DecidableEq n] (K : FinExt l) (V : Type) [AddCommGroup V] [Module ℚ_[l] V] (b : Basis n ℚ_[l] V) (ρ : Representation ℚ_[l] ↥(GK K) V) (Q : GL n P.R.BdR), (∀ g : ↥(GK K), (LinearMap.toMatrix b b (ρ g)).map (algebraMap ℚ_[l] P.R.BdR) * (Q : Matrix n n P.R.BdR).map (P.actQdR (g : GQ l)) = Q) → IsDR (P.PD K) ρ := by sorry
