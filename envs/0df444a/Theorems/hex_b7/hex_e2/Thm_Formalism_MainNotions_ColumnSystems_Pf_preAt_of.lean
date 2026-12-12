-- Prove2me | Theorems.hex_b7.hex_e2.Thm_Formalism_MainNotions_ColumnSystems_Pf_preAt_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.preAt_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:40.019755+00:00
-- url     : https://prove2.me/theorems/b7e2c4a1-db33-5787-8685-e13a17aa6234
-- title:
--   Pf: pre At of
-- statement:
--   The Pf construction uses the pre At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnPolynomialCovectorZero.lean#L122-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnPolynomialCovectorZero.lean#L122-L136

import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin

theorem Formalism.MainNotions.ColumnSystems.Pf.preAt_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hroom : RoomAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    PreAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
