-- Prove2me | Theorems.hex_b6.hex_28.Thm_MassDataMassesW_kCompactOpen_of_std
-- name    : MassDataMassesW.kCompactOpen_of_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:54:52.684123+00:00
-- url     : https://prove2.me/theorems/b6281843-4b89-5031-b155-5fd693f49b7d
-- title:
--   Mass Data Masses W: k Compact Open of std
-- statement:
--   The Mass Data Masses W construction uses the k Compact Open of std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L190-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/LatHat.lean#L190-L191

import Definitions.hex_f6.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsCompactStabGLHat
import Definitions.hex_dc.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ProdFirstProjectionSmul
import Definitions.hex_17.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_LatHat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataMassesW
open KCptW

theorem MassDataMassesW.kCompactOpen_of_std (hO : StdHatOpen) (hC : StdHatCompact) : KCompactOpen := by sorry
