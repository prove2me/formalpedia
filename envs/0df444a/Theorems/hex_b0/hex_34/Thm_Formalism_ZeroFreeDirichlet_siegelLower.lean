-- Prove2me | Theorems.hex_b0.hex_34.Thm_Formalism_ZeroFreeDirichlet_siegelLower
-- name    : Formalism.ZeroFreeDirichlet.siegelLower
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:38:37.494671+00:00
-- url     : https://prove2.me/theorems/b03487a5-b8f9-48a1-b826-4724e693a8df
-- title:
--   Zero Free Dirichlet: siegel Lower
-- statement:
--   The Zero Free Dirichlet construction uses the siegel Lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/FinalSiegel.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LandauZeroFreeBounds/FinalSiegel.lean#L17-L19

import Definitions.hex_22.hex_51.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_CharExists
import Definitions.hex_fd.hex_a5.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_BqCoeff
import Definitions.hex_6a.hex_54.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_BqEntire
import Definitions.hex_9c.hex_f2.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_BqGrowth
import Definitions.hex_76.hex_e7.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LFunctionOneUpperBound
import Definitions.hex_20.hex_03.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_BqKeyOf
import Definitions.hex_a7.hex_5f.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_ZetaNegReal
import Definitions.hex_06.hex_af.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_LRealPos
import Definitions.hex_1a.hex_d7.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_SameCharacterLFunctionOne
import Definitions.hex_37.hex_96.Def_Formalism_LandauZeroFreeBounds_ExceptionalZeroBounds_SiegelOf
import Definitions.hex_ab.hex_74.Def_Formalism_LandauZeroFreeBounds_FinalSiegel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ZeroFreeDirichlet

theorem Formalism.ZeroFreeDirichlet.siegelLower : SiegelLower := by sorry
