-- Prove2me | Theorems.hex_4a.hex_71.Thm_GlobalTheory_T_semistablePeriodRing_galois_invariants_iff_const
-- name    : GlobalTheory.T.semistablePeriodRing_galois_invariants_iff_const
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T07:17:44.932596+00:00
-- url     : https://prove2.me/theorems/4a71ba35-f748-5443-b6b7-d272dd3cee6c
-- title:
--   T: semistable Period Ring galois invariants iff const
-- statement:
--   The T construction uses the semistable Period Ring galois invariants iff const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistablePeriodRingGaloisInvariantsIffConstStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistablePeriodRingGaloisInvariantsIffConstStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodRingGaloisInvariantsIffConst
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_3e.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodRingGaloisInvariantsIffConstStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semistablePeriodRing_galois_invariants_iff_const : ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI) (K : FinExt l) (x : Bst P), (∀ g : ↥(GK K), actSt P (g : GQ l) x = x) ↔ ∃ c : ↥(K0 K), x = Polynomial.C (algebraMap ↥(K0 K) P.R.B c) := by sorry
