-- Prove2me | Theorems.hex_50.hex_ee.Thm_P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration__VB_inj_742643464075
-- name    : P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration__VB_inj_742643464075
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:21.665639+00:00
-- url     : https://prove2.me/theorems/50ee1978-1784-571f-a45d-95cc7c5090a4
-- title:
--   P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration  VB inj 742643464075: P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration  VB inj 74264346
-- statement:
--   The P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration  VB inj 742643464075 construction uses the P2 M Formalism Main Notions N Frobenius Power Series Arc Length Three Filtration  VB inj 742643464075 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcLenThreeThickLetters.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ArcLenThreeThickLetters.lean#L24-L33

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_52.hex_0a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcGamLiftCore
import Definitions.hex_80.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_Pi0MemADelta
import Definitions.hex_64.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ArcLenThreeThickLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {PD : PeriodData G Qp K₀ K B BdR}
open Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeFiltration

theorem P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration__VB_inj_742643464075 (T : LocLat G Qp LL O) : Function.Injective (φVB PD (LL := LL) (V := T.V)) := by sorry

alias «Formalism».«MainNotions».«N».«FrobeniusPowerSeries».«ArcLengthThreeFiltration».«φVB_inj» := P2M_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeFiltration__VB_inj_742643464075
