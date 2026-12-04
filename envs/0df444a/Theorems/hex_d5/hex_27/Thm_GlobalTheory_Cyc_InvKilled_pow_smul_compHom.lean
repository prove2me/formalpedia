-- Prove2me | Theorems.hex_d5.hex_27.Thm_GlobalTheory_Cyc_InvKilled_pow_smul_compHom
-- name    : GlobalTheory.Cyc.InvKilled.pow_smul_compHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:08.858068+00:00
-- url     : https://prove2.me/theorems/d5273455-79ad-5e98-8ac1-ab3e49418058
-- title:
--   Inv Killed: pow smul comp Hom
-- statement:
--   The Inv Killed construction uses the pow smul comp Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L96-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvariantsVanishAtPrimeOfAdmissible.lean#L96-L104

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_42.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTauComponentFrameOfLatticeStatement
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulMemOfTwistedInvariantModLatticeStatement
import Definitions.hex_7b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegralStatement
import Definitions.hex_53.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowSmulMemOL
import Definitions.hex_cc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsVanishAtPrimeOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvKilled
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Cyc.InvKilled.pow_smul_compHom {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp]
    [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    (T : LocLat G Qp LL O) (φ : ℤ_[l] →+* O) :
    letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T φ
    ∀ (k : ℕ) (t : ↥T.L.T),
      ((((l : ℤ_[l]) ^ k) • t : ↥T.L.T) : T.V) = (l : LL) ^ k • (t : T.V) := by sorry
