-- Prove2me | Theorems.hex_79.hex_4f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_exists_moduli_model_nonempty_points
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.exists_moduli_model_nonempty_points
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:51:57.318489+00:00
-- url     : https://prove2.me/theorems/794f6b31-12db-559b-8b23-abf514ff703c
-- title:
--   Inh: exists moduli model nonempty points
-- statement:
--   The Inh construction uses the exists moduli model nonempty points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L1030-L1036
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/SubsingletonQuotientOfIdealEqTop.lean#L1030-L1036

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
open Formalism.MainNotions.DIV.Inh Formalism.MainNotions.DIV.Inh.LocalProvisionModel

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.exists_moduli_model_nonempty_points (D : D7) : ∃ P : ModuliIntegralCharts.Prov D, (∀ j, 1 ≤ j → j ≤ D.R.m → HasDat P j) ∧
    ∀ (d : P.Dat) (p : ℕ), Nonempty ((P.loc d p).Pt (P.loc d p).YY) := by sorry
