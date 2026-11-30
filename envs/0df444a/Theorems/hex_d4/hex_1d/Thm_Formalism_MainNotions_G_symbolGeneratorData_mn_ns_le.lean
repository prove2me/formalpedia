-- Prove2me | Theorems.hex_d4.hex_1d.Thm_Formalism_MainNotions_G_symbolGeneratorData_mn_ns_le
-- name    : Formalism.MainNotions.G.symbolGeneratorData.mn_ns_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:05.221906+00:00
-- url     : https://prove2.me/theorems/d41d4424-a71f-5135-871c-17eaf18ee269
-- title:
--   symbol Generator Data: mn ns le
-- statement:
--   The symbol Generator Data construction uses the mn ns le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L128-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LeadingDepthOneMemClosure.lean#L128-L148

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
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
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.mn_ns_le (mon : Fin n' × Fin (r + K) →₀ ℕ) (hmon : IsLabel p X.Fr mon) (s : Fin n') (hs : s ∈ X.Fr.TT) :
    mn_ns r mon s ≤ (r + K) * X.Q := by sorry
