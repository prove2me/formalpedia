-- Prove2me | Theorems.hex_52.hex_7c.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_Arow_newer
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_newer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:38:59.481818+00:00
-- url     : https://prove2.me/theorems/527c24a1-15b7-5dd3-a8b6-f1aa6475a115
-- title:
--   symbol Generator Data: dv Arow newer
-- statement:
--   The symbol Generator Data construction uses the dv Arow newer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L262-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L262-L274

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r)
variable {F} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_Arow_newer (hV : F.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r) (x : ℤ) (l : ℕ) (hl : l < r) (y : ℤ)
    (hy : posOf n' y ∈ F.TT ∧ Even y) (hyx : y < x) (h : Arow F x l < y) : ∃ l' < l, y = Arow F x l' := by sorry
