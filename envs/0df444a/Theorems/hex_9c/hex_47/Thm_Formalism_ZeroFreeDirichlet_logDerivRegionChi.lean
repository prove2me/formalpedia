-- Prove2me | Theorems.hex_9c.hex_47.Thm_Formalism_ZeroFreeDirichlet_logDerivRegionChi
-- name    : Formalism.ZeroFreeDirichlet.logDerivRegionChi
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:38:25.990529+00:00
-- url     : https://prove2.me/theorems/9c47bd87-2926-4bea-90f6-8da5596732f5
-- title:
--   Zero Free Dirichlet: log Deriv Region Chi
-- statement:
--   The Zero Free Dirichlet construction uses the log Deriv Region Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/SiegelWalfiszAPOfSiegelLower.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/SiegelWalfiszAPOfSiegelLower.lean#L17-L18

import Definitions.hex_b7.hex_9a.Def_Formalism_LandauZeroFreeBounds_NoZeroComplex
import Definitions.hex_ab.hex_74.Def_Formalism_LandauZeroFreeBounds_FinalSiegel
import Definitions.hex_20.hex_c9.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LandauLocal3
import Definitions.hex_fd.hex_33.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_PerronChi
import Definitions.hex_4c.hex_ab.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_RectShiftChi
import Definitions.hex_a7.hex_77.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LogDerivRegionChiOf
import Definitions.hex_05.hex_38.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_SmoothChiOf
import Definitions.hex_7e.hex_b5.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_PsiChiBoundOf
import Definitions.hex_cb.hex_bd.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LDerivNearOne
import Definitions.hex_a2.hex_b6.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ExcBoundOf
import Definitions.hex_9a.hex_59.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_SiegelWalfiszOf
import Definitions.hex_9e.hex_9f.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_SiegelWalfiszAPOf
import Definitions.hex_46.hex_59.Def_Formalism_ZeroFreeRegion_LogDerivRegion
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.logDerivRegionChi : LogDerivRegionChi := by sorry
