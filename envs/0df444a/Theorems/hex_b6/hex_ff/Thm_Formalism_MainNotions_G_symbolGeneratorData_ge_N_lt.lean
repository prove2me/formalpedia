-- Prove2me | Theorems.hex_b6.hex_ff.Thm_Formalism_MainNotions_G_symbolGeneratorData_ge_N_lt
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ge_N_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:50.361416+00:00
-- url     : https://prove2.me/theorems/b6ff95e3-0307-5cea-8a6e-05cc6c84ca07
-- title:
--   symbol Generator Data: ge N lt
-- statement:
--   The symbol Generator Data construction uses the ge N lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/GeOldest.lean#L38-L46

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_27.hex_41.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeOldest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)

theorem Formalism.MainNotions.G.symbolGeneratorData.ge_N_lt {x y1 y2 : ℤ} (h12 : y1 < y2) (h2 : y2 < x) (hT : posOf n' y2 ∈ F.TT) (hE : Even y2) :
    geN F x y2 < geN F x y1 := by sorry
