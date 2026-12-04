-- Prove2me | Theorems.hex_9a.hex_38.Thm_GlobalTheory_WachRankOne_pow_eq_of_frob
-- name    : GlobalTheory.WachRankOne.pow_eq_of_frob
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:31:52.58227+00:00
-- url     : https://prove2.me/theorems/9a389793-bcf1-55ae-82c9-07dfbccbc87d
-- title:
--   Wach Rank One: pow eq of frob
-- statement:
--   The Wach Rank One construction uses the pow eq of frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNoetherianRingOL.lean#L168-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsNoetherianRingOL.lean#L168-L208

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
variable [IsDomain O]

theorem GlobalTheory.WachRankOne.pow_eq_of_frob [IsNoetherianRing O] {g : W.Gam} {J : O⟦X⟧ →ₐ[O] O⟦X⟧} (hJ : QFrame W g J)
    (hg : W.γ₀ g X = (1 + X) ^ (1 + PD.p) - 1) {β : W.DD T}
    (hN : W.N T = Submodule.span (LetA O n) {β})
    (hi : ∀ a b : LetA O n, a • β = b • β → a = b) {k : ℕ} {f : LetA O n} (hf : W.q ^ k • W.φD T β = f • β)
    {i : ZMod n} {m : ℕ} {u : (O⟦X⟧)ˣ} (hu : f i = W.q₀ ^ m * u) {y z : W.DD T} (hy : y ∈ W.N T)
    (hz : z ∈ W.N T) (hγ : W.γD T g β - β = W.π₀ • y) {c : O}
    (hc : (letE i : LetA O n) • (y - c • β) = (W.π₀ + (PD.p : LetA O n)) • z) :
    (1 + (PD.p : O)) ^ k = (1 + (PD.p : O)) ^ m * (1 - PD.p * c) := by sorry
