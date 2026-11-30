-- Prove2me | Theorems.hex_89.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:25:58.974384+00:00
-- url     : https://prove2.me/theorems/89cd312b-0e5e-5a17-a03c-29a3338fe4d2
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series NTB  A let E ac3cad67f4b3: P2 M Formalism Main Notions N Frobenius Power Series NTB  A let E ac3cad67f4b3
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series NTB  A let E ac3cad67f4b3 construction uses the P2 M Formalism Main Notions N Frobenius Power Series NTB  A let E ac3cad67f4b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCrystalline.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/RingDataOfCrystalline.lean#L35-L42

import Definitions.hex_bf.hex_0f.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCoreT
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_c1.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaPi0EqPi0MulUnit
import Definitions.hex_ad.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_CmpDSmulLetter
import Definitions.hex_43.hex_5a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCrystalline
import Theorems.hex_34.hex_cd.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_GS__A_letE_a31227fbc73d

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

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3 (g : W.Gam) (c : ZMod n) : W.γA g (letE c) = letE c := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«NTB».«γA_letE» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_NTB__A_letE_ac3cad67f4b3
