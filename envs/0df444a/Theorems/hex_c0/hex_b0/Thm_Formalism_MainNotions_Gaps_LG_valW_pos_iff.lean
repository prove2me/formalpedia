-- Prove2me | Theorems.hex_c0.hex_b0.Thm_Formalism_MainNotions_Gaps_LG_valW_pos_iff
-- name    : Formalism.MainNotions.Gaps.LG.valW_pos_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:09:13.046848+00:00
-- url     : https://prove2.me/theorems/c0b05dbc-b2f3-5d29-9353-75d8446cf2e7
-- title:
--   LG: val W pos iff
-- statement:
--   The LG construction uses the val W pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGap.lean#L256-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LevGap.lean#L256-L266

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat
import Definitions.hex_01.hex_9b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapSplit
import Definitions.hex_ea.hex_47.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLoc
import Definitions.hex_ec.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapStab
import Definitions.hex_f0.hex_3e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapCls
import Definitions.hex_6f.hex_b3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapTop
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_26.hex_11.Def_Formalism_SharpRestriction_InertJacobiLevels_TrivialDatumMultiplicitySpaceSubsingleton
import Definitions.hex_d9.hex_08.Def_Formalism_LocalRingCardinality_DataMink
import Definitions.hex_58.hex_b5.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LG
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.FrobeniusOrbits Formalism.MainNotions.Inhab
open scoped TensorProduct

theorem Formalism.MainNotions.Gaps.LG.valW_pos_iff {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) (y : K) :
    (0 : WithTop ℤ) < PlacesToy.valW w y ↔ w.valuation K y < 1 := by sorry
