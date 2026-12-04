-- Prove2me | Theorems.hex_c9.hex_c3.Thm_GlobalTheory_PMon_ResR_latC_smul_of_fr_fixed
-- name    : GlobalTheory.PMon.ResR.latC_smul_of_fr_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T04:48:30.627573+00:00
-- url     : https://prove2.me/theorems/c9c3e6f7-d357-5fbe-b670-3ec39e532644
-- title:
--   Res R: lat C smul of fr fixed
-- statement:
--   The Res R construction uses the lat C smul of fr fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobFixedLatticeConditionSmulOfFrobeniusFixed.lean#L10-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobFixedLatticeConditionSmulOfFrobeniusFixed.lean#L10-L33

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_29.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDetResMat
import Definitions.hex_22.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobFixedLatticeConditionSmulOfFrobeniusFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PMon.ResR TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.ResR

theorem GlobalTheory.PMon.ResR.latC_smul_of_fr_fixed : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (r : ℕ) (n : Type) [Fintype n] [DecidableEq n] (U : Fin r → GL n P.R.BdR) (x y : Fin r × n) (a : n → P.R.B) (e : ↥(MaximalUnramifiedExtension l)), fr l r e = e → LatC P U x y a → LatC P U x y (e • a) := by sorry
