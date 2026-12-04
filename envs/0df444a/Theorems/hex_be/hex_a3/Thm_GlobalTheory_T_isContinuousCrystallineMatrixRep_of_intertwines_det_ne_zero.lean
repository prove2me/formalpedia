-- Prove2me | Theorems.hex_be.hex_a3.Thm_GlobalTheory_T_isContinuousCrystallineMatrixRep_of_intertwines_det_ne_zero
-- name    : GlobalTheory.T.isContinuousCrystallineMatrixRep_of_intertwines_det_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:27:07.905197+00:00
-- url     : https://prove2.me/theorems/bea3015d-6db1-53b6-99db-b4c0763a5413
-- title:
--   T: is Continuous Crystalline Matrix Rep of intertwines det ne zero
-- statement:
--   The T construction uses the is Continuous Crystalline Matrix Rep of intertwines det ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement.lean#L6-L7

import Mathlib
import Definitions.hex_95.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDet
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isContinuousCrystallineMatrixRep_of_intertwines_det_ne_zero : ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (f n : ℕ) (emb : ZMod f → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)) (r r' : ↥(GK K) →* GL (Fin n) ↥(OL LL)) (U : ZMod f → Multiset ℤ) (a : Mx ↥(OL LL) n n), MatGood P emb r U → Tw r' r a → a.det ≠ 0 → MatGood P emb r' U := by sorry
