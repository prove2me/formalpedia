-- Prove2me | Theorems.hex_b2.hex_08.Thm_GlobalTheory_RedDense_exists_closed_stab
-- name    : GlobalTheory.RedDense.exists_closed_stab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:33:42.983657+00:00
-- url     : https://prove2.me/theorems/b2081ee6-fc0a-52d6-b736-c07c3e9cf2bc
-- title:
--   Red Dense: exists closed stab
-- statement:
--   The Red Dense construction uses the exists closed stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfFixedByDeltaGammaLifts.lean#L87-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FixedOfFixedByDeltaGammaLifts.lean#L87-L113

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_04.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedOfFixedByDeltaGammaLifts
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc GlobalTheory.HerrClass
open GlobalTheory GlobalTheory.RedDense
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.RedDense.exists_closed_stab {G Qp LL O k : Type} [Group G] [TopologicalSpace G] [Field Qp] [Field LL]
    [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL] [IsTopologicalRing LL] [Field k]
    [Algebra O k] (hO : IsOpen (Set.range (algebraMap O LL))) {c : O} (hc : algebraMap O LL c ≠ 0)
    (hk : algebraMap O k c = 0) (T : LocLat G Qp LL O) (A : Ob k G) (q : ↥T.L.T →ₗ[O] (Fin A.m → k))
    (hq : Onto T A q) (t : Fin A.m → k) :
    ∃ U : Subgroup G, IsClosed (U : Set G) ∧ ∀ g, g ∈ U ↔ A.ρ g t = t := by sorry
