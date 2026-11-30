-- Prove2me | Theorems.hex_ca.hex_96.Thm_Formalism_MainNotions_Pf14_symbol_realisable_iff_general_rank
-- name    : Formalism.MainNotions.Pf14.symbol_realisable_iff_general_rank
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:49:56.656922+00:00
-- url     : https://prove2.me/theorems/ca962201-7ddb-492f-a4d4-1c9e21070551
-- title:
--   Pf14: symbol realisable iff general rank
-- statement:
--   The Pf14 construction uses the symbol realisable iff general rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SymbolRealisableIffGeneralRank.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/SymbolRealisableIffGeneralRank.lean#L51-L53

import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
import Definitions.hex_93.hex_55.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_MultidegreeBoundLeA
import Definitions.hex_9a.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_SymbolRealisableIffGeneralRank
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable (p n' : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p n') O] (w : O)

theorem Formalism.MainNotions.Pf14.symbol_realisable_iff_general_rank {m r K : ℕ} [NeZero r] [NeZero K] (hk : m + 1 = r + K) (hrk : r ≤ m + 1) (F : Frames n' r)
    (XXs : ℤ → Submodule O (SegRing O r K)) (deg dTop : Fin n' → ℕ) (c' Q E₀ : ℕ) :
    SymbolRealisableAt p n' O w hk hrk F XXs deg dTop c' Q E₀ ↔ SymbolRealisableGeneralRank p n' O w hk hrk F XXs deg dTop c' Q E₀ := by sorry
