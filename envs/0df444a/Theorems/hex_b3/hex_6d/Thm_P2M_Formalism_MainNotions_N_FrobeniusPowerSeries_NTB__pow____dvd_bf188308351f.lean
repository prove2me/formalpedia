-- Prove2me | Theorems.hex_b3.hex_6d.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:04:29.328814+00:00
-- url     : https://prove2.me/theorems/b36d75dc-6cb8-5e7c-9095-de04bb3621b6
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series NTB  pow    dvd bf188308351f: P2 M Formalism Main Notions N Frobenius Power Series NTB  pow    dvd bf188308351f
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series NTB  pow    dvd bf188308351f construction uses the P2 M Formalism Main Notions N Frobenius Power Series NTB  pow    dvd bf188308351f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCrystalline.lean#L274-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCrystalline.lean#L274-L293

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.NTB
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
variable (W : LocWach PD LL O v n)
variable {W}

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f (hR : GS.RD W) : ∀ s : ℕ, ∀ k < s, ∃ h ∈ W.AΔ, (W.φA ^ s) W.π₀ = ps W k * h := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«NTB».«φpow_π₀_dvd» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__pow____dvd_bf188308351f
