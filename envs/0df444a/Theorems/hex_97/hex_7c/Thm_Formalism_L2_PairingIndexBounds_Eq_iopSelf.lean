-- Prove2me | Theorems.hex_97.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Eq_iopSelf
-- name    : Formalism.L2.PairingIndexBounds.Eq.iopSelf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:27.296918+00:00
-- url     : https://prove2.me/theorems/977ca123-6b8a-50ad-a65b-ec5943584266
-- title:
--   Eq: iop Self
-- statement:
--   The Eq construction uses the iop Self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/CharacterFactorUnitaryAction.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/CharacterFactorUnitaryAction.lean#L10-L25

import Definitions.hex_97.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_NormOneUnitIdealAlt
import Definitions.hex_8c.hex_a7.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_CharacterFactorUnitaryAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H

theorem Formalism.L2.PairingIndexBounds.Eq.iopSelf (D : D7) : IopSelf D := by sorry
