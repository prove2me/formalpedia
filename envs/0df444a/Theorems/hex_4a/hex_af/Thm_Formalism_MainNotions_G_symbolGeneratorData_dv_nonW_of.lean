-- Prove2me | Theorems.hex_4a.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_nonW_of
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:33:16.501839+00:00
-- url     : https://prove2.me/theorems/4aaf9c96-58ee-45b0-a29c-10e5a523098e
-- title:
--   symbol Generator Data: dv non W of
-- statement:
--   The symbol Generator Data construction uses the dv non W of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L358-L360
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L358-L360

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' r : ℕ} [NeZero n'] {F : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_nonW_of (j : ℤ) (i : Fin (Mj F j)) (h : ¬ F.IsW j (eL F j i)) : eL F j i ∈ nonW F j := by sorry
