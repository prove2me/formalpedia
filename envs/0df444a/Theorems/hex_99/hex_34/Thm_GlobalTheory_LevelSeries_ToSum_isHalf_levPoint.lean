-- Prove2me | Theorems.hex_99.hex_34.Thm_GlobalTheory_LevelSeries_ToSum_isHalf_levPoint
-- name    : GlobalTheory.LevelSeries.ToSum.isHalf_levPoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:45:39.101476+00:00
-- url     : https://prove2.me/theorems/99344df0-cc03-5288-8ba8-210e361b1d6a
-- title:
--   To Sum: is Half lev Point
-- statement:
--   The To Sum construction uses the is Half lev Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelPointsTranslateMeanOfIntegralCombinat.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLevelPointsTranslateMeanOfIntegralCombinat.lean#L215-L222

import Mathlib
import Definitions.hex_2a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValRingLocRing
import Definitions.hex_c5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TranslateSumVacuumMovedByAdelicPair
import Definitions.hex_df.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergOperatorFixThetaDatumAwaySplitPlaces
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_06.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DatumFnLevPeriod
import Definitions.hex_eb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MovedLevPoint
import Definitions.hex_01.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointsTranslateMeanOfIntegralCombinat
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries GlobalTheory.LevelSeries.ToSum

theorem GlobalTheory.LevelSeries.ToSum.isHalf_levPoint {D : D7} {H : Geo.Tor.Host D.host.E} {Dw : Datum H} (V W : HSp D) (l₂ : Geo.Tor.Level H)
    (ι : Dw.La →ₗ[𝓞 D.host.E] (Fin W.rank → D.host.E)) {e : AE D} (he : IsHalfIdem l₂ e) (q : Fin V.rank → LevQ Dw l₂) :
    IsHalf e (levPoint V W l₂ ι e q) := by sorry
