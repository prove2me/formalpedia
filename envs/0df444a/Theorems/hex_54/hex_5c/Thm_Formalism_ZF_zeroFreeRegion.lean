-- Prove2me | Theorems.hex_54.hex_5c.Thm_Formalism_ZF_zeroFreeRegion
-- name    : Formalism.ZF.zeroFreeRegion
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:12:17.664822+00:00
-- url     : https://prove2.me/theorems/545c68fe-f2aa-40c6-a00d-262110e43a96
-- title:
--   ZF: zero Free Region
-- statement:
--   The ZF construction uses the zero Free Region property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZeroFreeRegion/FinalZFR.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ZeroFreeRegion/FinalZFR.lean#L17-L19

import Definitions.hex_f6.hex_43.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivBound
import Definitions.hex_96.hex_d9.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFactor
import Definitions.hex_15.hex_5c.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LandauLocalOf
import Definitions.hex_25.hex_f8.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ThreeFourOne
import Definitions.hex_03.hex_58.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_LogDerivRight
import Definitions.hex_74.hex_95.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaGrowth
import Definitions.hex_61.hex_1a.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZetaInvBound
import Definitions.hex_db.hex_47.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_SmallHeight
import Definitions.hex_d5.hex_ee.Def_Formalism_ZeroFreeRegion_ZetaLogDerivativeBounds_ZeroFreeOf
import Definitions.hex_a7.hex_8e.Def_Formalism_ZeroFreeRegion_FinalZFR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ZF

theorem Formalism.ZF.zeroFreeRegion : ZeroFreeRegion := by sorry
