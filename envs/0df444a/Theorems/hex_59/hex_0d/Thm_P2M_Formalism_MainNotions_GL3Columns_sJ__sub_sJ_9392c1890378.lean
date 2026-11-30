-- Prove2me | Theorems.hex_59.hex_0d.Thm_P2M_Formalism_MainNotions_GL3Columns_sJ__sub_sJ_9392c1890378
-- name    : P2M_Formalism_MainNotions_GL3Columns_sJ__sub_sJ_9392c1890378
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:06:26.162045+00:00
-- url     : https://prove2.me/theorems/590d52c5-c137-4514-9635-4782ab67ff8e
-- title:
--   P2 M Formalism Main Notions GL3 Columns s J  sub s J 9392c1890378: P2 M Formalism Main Notions GL3 Columns s J  sub s J 9392c1890378
-- statement:
--   The P2 M Formalism Main Notions GL3 Columns s J  sub s J 9392c1890378 construction uses the P2 M Formalism Main Notions GL3 Columns s J  sub s J 9392c1890378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L839-L843
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L839-L843

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3
open Formalism.MainNotions.G

theorem P2M_Formalism_MainNotions_GL3Columns_sJ__sub_sJ_9392c1890378 (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) :
    sJ' D u τ i - sJ D u τ i = -(((D.R.t : ℚ) + 1) / 2) := by sorry

alias «Formalism».«MainNotions».«GL3Columns».«sJ'_sub_sJ» := P2M_Formalism_MainNotions_GL3Columns_sJ__sub_sJ_9392c1890378
