-- Prove2me | Theorems.hex_c0.hex_d9.Thm_Formalism_MainNotions_G_symbolGeneratorData_segment_substitution_eq_rename
-- name    : Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_eq_rename
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:57:20.220052+00:00
-- url     : https://prove2.me/theorems/c0d91bf0-29c3-5a2d-9e80-ceb485a58942
-- title:
--   symbol Generator Data: segment substitution eq rename
-- statement:
--   The symbol Generator Data construction uses the segment substitution eq rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L225-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L225-L247

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {O} [IsDomain O] [Fact p.Prime]

theorem Formalism.MainNotions.G.symbolGeneratorData.segment_substitution_eq_rename (Y : MvPolynomial (Fin (Mj F j) × Fin (r + K)) O) :
    MvPolynomial.map (algebraMap O (KK O)) (phSeg O K p F j (plnm F j O K Y)) =
      rename (rho F j (r + K)) (powSubst p (LLs F j) (F.fr j (r - 1)) Y) := by sorry
