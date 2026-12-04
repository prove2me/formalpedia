-- Prove2me | Theorems.hex_d2.hex_35.Thm_GlobalTheory_WachPlace_matGood_of_tw
-- name    : GlobalTheory.WachPlace.matGood_of_tw
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:06:03.741139+00:00
-- url     : https://prove2.me/theorems/d235d09e-31b8-5f43-bf02-a0754c8f9e80
-- title:
--   Wach Place: mat Good of tw
-- statement:
--   The Wach Place construction uses the mat Good of tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsContinuousCrystallineMatrixRepOfIntertwinesDet.lean#L12-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsContinuousCrystallineMatrixRepOfIntertwinesDet.lean#L12-L46

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_6e.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsCrystallineJumpsOfIsIsoMatrixGaloisRepresentat
import Definitions.hex_95.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDet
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachPlace

theorem GlobalTheory.WachPlace.matGood_of_tw {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (f n : ℕ)
    (emb : ZMod f → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1)) (r r' : ↥(GK K) →* GL (Fin n) ↥(OL LL))
    (U : ZMod f → Multiset ℤ) (a : Mx ↥(OL LL) n n) :
    MatGood P emb r U → Tw r' r a → a.det ≠ 0 → MatGood P emb r' U := by sorry
