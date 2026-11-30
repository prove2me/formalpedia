-- Prove2me | Theorems.hex_66.hex_ed.Thm_Formalism_MainNotions_G_symbolGeneratorData_depth_filtration_rename
-- name    : Formalism.MainNotions.G.symbolGeneratorData.depth_filtration_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:55:53.615401+00:00
-- url     : https://prove2.me/theorems/66ed39fe-f13f-5ad9-9712-1e76a435b79d
-- title:
--   symbol Generator Data: depth filtration rename
-- statement:
--   The symbol Generator Data construction uses the depth filtration rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L69-L82

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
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

theorem Formalism.MainNotions.G.symbolGeneratorData.depth_filtration_rename {O : Type*} [CommRing O] [IsDomain O] {σ τ : Type*} {w : O} (f : σ → τ)
    {P : MvPolynomial σ (KK O)} {j : ℕ} (hP : InWj w P j) : InWj w (rename f P) j := by sorry
