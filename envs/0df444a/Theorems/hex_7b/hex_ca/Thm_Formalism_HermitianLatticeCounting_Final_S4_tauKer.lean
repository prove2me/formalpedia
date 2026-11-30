-- Prove2me | Theorems.hex_7b.hex_ca.Thm_Formalism_HermitianLatticeCounting_Final_S4_tauKer
-- name    : Formalism.HermitianLatticeCounting.Final.S4.tauKer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T11:40:09.115009+00:00
-- url     : https://prove2.me/theorems/7bcadeba-e351-4001-942c-f3d4fe11aec2
-- title:
--   S4: tau Ker
-- statement:
--   The S4 construction uses the tau Ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/ValuationProductBound.lean#L16-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FlagUnipotentLattices/ValuationProductBound.lean#L16-L16

import Definitions.hex_7d.hex_29.Def_Formalism_FlagUnipotentLattices_PairingOrthogonalComplement
import Definitions.hex_5b.hex_95.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_SuperdiagonalAdditionInvariance
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Theorems.hex_92.hex_9c.Thm_Formalism_HermitianLatticeCounting_P_S4aux_Part2_tauKer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.Final Formalism.HermitianLatticeCounting.Final.S4

theorem Formalism.HermitianLatticeCounting.Final.S4.tauKer : Formalism.HermitianLatticeCounting.S4.TauKer := by sorry
