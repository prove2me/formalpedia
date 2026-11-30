-- Prove2me | Theorems.hex_d3.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_frobCong
-- name    : Formalism.MainNotions.LemmaBAlt.frobCong
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:35:55.712312+00:00
-- url     : https://prove2.me/theorems/d38acffd-68d6-58c7-a537-f2ac5baddb29
-- title:
--   Lemma BAlt: frob Cong
-- statement:
--   The Lemma BAlt construction uses the frob Cong property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L29-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L29-L52

import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
import Definitions.hex_15.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LatticeCountingFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime]

theorem Formalism.MainNotions.LemmaBAlt.frobCong (hf : 1 ≤ f) : FrobCong p f := by sorry
