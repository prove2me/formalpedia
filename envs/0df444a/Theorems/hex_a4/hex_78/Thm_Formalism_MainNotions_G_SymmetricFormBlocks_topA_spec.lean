-- Prove2me | Theorems.hex_a4.hex_78.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_topA_spec
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.topA_spec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:53:07.920147+00:00
-- url     : https://prove2.me/theorems/a478ff2c-f8be-5a48-9ead-e3a11dd28d07
-- title:
--   Symmetric Form Blocks: top A spec
-- statement:
--   The Symmetric Form Blocks construction uses the top A spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/RatioConditionOfSegFacts.lean#L30-L44

import Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
import Definitions.hex_30.hex_31.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RatioConditionOfSegFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}

theorem Formalism.MainNotions.G.SymmetricFormBlocks.topA_spec (dl : DCl X) (aTop : Fin X.s → ℕ) (ha : aTop ∈ cbox C0 CE1 CE2 X dl) (l : Fin X.s) :
    topA C0 CE1 CE2 X dl l ∈ X.winA ∧ ∑ c, dl.2 l c ≤ topA C0 CE1 CE2 X dl l ∧
      (X.S C0 CE1 CE2).P X.p l ∣ topA C0 CE1 CE2 X dl l - ∑ c, dl.2 l c ∧ aTop l ≤ topA C0 CE1 CE2 X dl l := by sorry
