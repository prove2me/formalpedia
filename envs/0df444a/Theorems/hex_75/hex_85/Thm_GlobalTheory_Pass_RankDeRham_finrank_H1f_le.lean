-- Prove2me | Theorems.hex_75.hex_85.Thm_GlobalTheory_Pass_RankDeRham_finrank_H1f_le
-- name    : GlobalTheory.Pass.RankDeRham.finrank_H1f_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:03:43.053+00:00
-- url     : https://prove2.me/theorems/7585aa3d-642f-5193-a1bd-2f6683c86707
-- title:
--   Rank De Rham: finrank H1f le
-- statement:
--   The Rank De Rham construction uses the finrank H1f le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfTmulOne.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfTmulOne.lean#L77-L82

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_31.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfTmulOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Module TensorProduct GlobalTheory.Pass
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.RankDeRham

theorem GlobalTheory.Pass.RankDeRham.finrank_H1f_le : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l), finrank ℚ_[l] ↥K.1 = 1 → LocalSituation.bkAll (P.PD K) → ∀ A : GRep ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL), IsDR (P.PD K) A.ρ → finrank ↥LL.1 (FiniteCohomology (P.PD K) A.ρ) ≤ finrank ↥LL.1 A.V := by sorry
