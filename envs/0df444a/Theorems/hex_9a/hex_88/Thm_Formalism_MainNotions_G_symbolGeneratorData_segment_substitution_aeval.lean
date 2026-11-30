-- Prove2me | Theorems.hex_9a.hex_88.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_aeval
-- name    : Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_aeval
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:38:15.700434+00:00
-- url     : https://prove2.me/theorems/9a88c3d3-3731-5488-b052-494c4a070b95
-- title:
--   symbol Generator Data: segment substitution aeval
-- statement:
--   The symbol Generator Data construction uses the segment substitution aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L190-L195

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ) (p : ℕ)
variable (K : ℕ)
variable (O : Type) [CommRing O]

theorem Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_aeval (Y : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) :
    phSeg O K p F j (plnm F j O K Y) =
      aeval (fun v => (X (rho F j (r + K) v) : RRing O n' (r + K)) ^ omL F j p v.1) Y := by sorry
