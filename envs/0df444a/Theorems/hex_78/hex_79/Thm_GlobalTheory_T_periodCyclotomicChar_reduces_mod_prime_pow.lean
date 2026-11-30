-- Prove2me | Theorems.hex_78.hex_79.Thm_GlobalTheory_T_periodCyclotomicChar_reduces_mod_prime_pow
-- name    : GlobalTheory.T.periodCyclotomicChar_reduces_mod_prime_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T22:03:42.205708+00:00
-- url     : https://prove2.me/theorems/787974c5-afb1-5670-afb1-791aeea88526
-- title:
--   T: period Cyclotomic Char reduces mod prime pow
-- statement:
--   The T construction uses the period Cyclotomic Char reduces mod prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodCyclotomicCharReducesModPrimePowStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodCyclotomicCharReducesModPrimePowStatement.lean#L11-L12

import Mathlib
import Definitions.hex_9a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodCyclotomicCharReducesModPrimePow
import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_1c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodCyclotomicCharReducesModPrimePowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.periodCyclotomicChar_reduces_mod_prime_pow : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (K : FinExt l) (r : ℕ) (g : ↥(GK K)), ∃ u : ℤ_[l], (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]) = (u : ℚ_[l]) ∧ (PadicInt.toZModPow r u : ZMod (l ^ r)) = ((Formalism.GaloisCohomology.cycK l K.1 r (IntermediateField.fixingSubgroupEquiv K.1 g) : (ZMod (l ^ r))ˣ) : ZMod (l ^ r)) := by sorry
