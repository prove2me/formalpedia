-- Prove2me | Theorems.hex_c5.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_bs_iter
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_bs_iter
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:22.462811+00:00
-- url     : https://prove2.me/theorems/c5fb52ad-c57d-54fd-a497-efb3f0a5281e
-- title:
--   Pf: nc bs iter
-- statement:
--   The Pf construction uses the nc bs iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcTsumOdd.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcTsumOdd.lean#L21-L24

import Definitions.hex_e2.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcCGNonneg
import Definitions.hex_c5.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcTsumOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_bs_iter (X : Formalism.MainNotions.G.Inst D L) (h t : Formalism.MainNotions.G.HH D) (i : ℕ) : X.bs h (t + i • h) = X.bs h t := by sorry
