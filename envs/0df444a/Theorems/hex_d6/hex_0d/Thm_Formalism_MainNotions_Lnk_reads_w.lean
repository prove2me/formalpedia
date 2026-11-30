-- Prove2me | Theorems.hex_d6.hex_0d.Thm_Formalism_MainNotions_Lnk_reads_w
-- name    : Formalism.MainNotions.Lnk.reads_w
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:24:22.230002+00:00
-- url     : https://prove2.me/theorems/d60dcec8-4baf-581c-912b-0fc04f32ec63
-- title:
--   Lnk: reads w
-- statement:
--   The Lnk construction uses the reads w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L223-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FrameCodeOfAdditive.lean#L223-L234

import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_66.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_RamificationTwoAndConjugationAtQAndD
import Definitions.hex_fd.hex_c8.Def_Formalism_SharpRestriction_GlobalSchurBounds_FrameCodeOfAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LHost Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ZetaZeroFreeRegion Formalism.MainNotions.ZetaZeroFreeRegion.Br

theorem Formalism.MainNotions.Lnk.reads_w {D : D7} {L : SizeData₂ D} {TT : Finset D.R.A} {a : D.R.A → ℝ}
    {w : Fin D.R.m → E0 × D.R.A → ℝ} (hr : Reads L D.R.toFrame D.R.m TT a w) (j : Fin D.R.m) (x : E0 × D.R.A)
    (hx : InPhi x) : w j x = wM D (LocalQuadraticParts.wAt D (j.val + 1)) x := by sorry
