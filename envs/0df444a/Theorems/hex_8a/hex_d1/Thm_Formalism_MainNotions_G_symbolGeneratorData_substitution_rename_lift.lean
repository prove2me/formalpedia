-- Prove2me | Theorems.hex_8a.hex_d1.Thm_Formalism_MainNotions_G_symbolGeneratorData_substitution_rename_lift
-- name    : Formalism.MainNotions.G.symbolGeneratorData.substitution_rename_lift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:43.567682+00:00
-- url     : https://prove2.me/theorems/8ad1b314-ce3f-5143-9115-a50e5f91340a
-- title:
--   symbol Generator Data: substitution rename lift
-- statement:
--   The symbol Generator Data construction uses the substitution rename lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L111-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L111-L139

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
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.symbolGeneratorData.substitution_rename_lift (w : O) (hn : Even n') (g : Matrix (Fin k) (Fin k) (WF p n'))
    (P : MvPolynomial (Fin (Mj F j) × Fin k) (KK O)) :
    subst p n' O w n' r g (rename (rho F j k) P) = rename (rho F j k) (liftSubst p n' O w r (LLs F j) g P) := by sorry
