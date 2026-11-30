-- Prove2me | Theorems.hex_b5.hex_2c.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist__pow_a0afbcba0901
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist__pow_a0afbcba0901
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:09:47.812739+00:00
-- url     : https://prove2.me/theorems/b52ca34c-0164-5b27-8f5f-c2aa18fa360f
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series GS dist  pow a0afbcba0901: P2 M Formalism Main Notions N Frobenius Power Series GS dist  pow a0afbcba0901
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series GS dist  pow a0afbcba0901 construction uses the P2 M Formalism Main Notions N Frobenius Power Series GS dist  pow a0afbcba0901 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCaseAOfP9.lean#L146-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCaseAOfP9.lean#L146-L160

import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.GS
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable {W : LocWach PD LL O v n} [IsDomain O] [IsDiscreteValuationRing O]

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist__pow_a0afbcba0901 (hR : RD W) (m : ℕ) :
    ∀ i, ((W.φA ^ m) W.π₀ i).map (IsLocalRing.residue O) ≠ 0 := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«GS».«dist_φpow» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS_dist__pow_a0afbcba0901
