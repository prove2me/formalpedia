-- Prove2me | Theorems.hex_a3.hex_59.Thm_P2M_Formalism_MainNotions_G_GramWindowAlt_cap_le__31a232672a8b
-- name    : P2M_Formalism_MainNotions_G_GramWindowAlt_cap_le__31a232672a8b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:06:44.864075+00:00
-- url     : https://prove2.me/theorems/a3597e11-b086-52d4-94f3-8436337e2915
-- title:
--   P2 M Formalism Main Notions G Gram Window Alt cap le  31a232672a8b: P2 M Formalism Main Notions G Gram Window Alt cap le  31a232672a8b
-- statement:
--   The P2 M Formalism Main Notions G Gram Window Alt cap le  31a232672a8b construction uses the P2 M Formalism Main Notions G Gram Window Alt cap le  31a232672a8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/FirstCoefficientLeDiv.lean#L15-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FockGramWindow/FirstCoefficientLeDiv.lean#L15-L28

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks

theorem P2M_Formalism_MainNotions_G_GramWindowAlt_cap_le__31a232672a8b {s r p : ℕ} (S : SegData s) (b : SegBlock s r) (B : ℝ) (hB : ∀ i, (S.bTop i : ℝ) ≤ B) (l : ℕ) :
    (cap p S b l : ℝ) ≤ S.A0 p + s * B := by sorry

alias «Formalism».«MainNotions».«G».«GramWindowAlt».«cap_le'» := P2M_Formalism_MainNotions_G_GramWindowAlt_cap_le__31a232672a8b
