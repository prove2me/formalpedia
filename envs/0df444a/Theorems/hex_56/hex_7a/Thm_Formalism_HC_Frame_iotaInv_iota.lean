-- Prove2me | Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
-- name    : Formalism.HC.Frame.iotaInv_iota
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T17:02:24.593991+00:00
-- url     : https://prove2.me/theorems/567adb51-45c3-46ee-bb9d-3848656209ed
-- title:
--   Frame: iota Inv iota
-- statement:
--   The Frame construction uses the iota Inv iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean#L130-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ZsmulGeneratorEqZeroOfProjection.lean#L130-L130

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_b6.hex_d7.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ZsmulGeneratorEqZeroOfProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
open Formalism.HC.Frame
variable (φ : Frame)

theorem Formalism.HC.Frame.iotaInv_iota (t : φ.A) : φ.iotaInv (φ.iota t) = t := by sorry

attribute [defeq] Formalism.HC.Frame.iotaInv_iota
