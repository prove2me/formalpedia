-- Prove2me | Theorems.hex_6f.hex_4b.Thm_Formalism_MainNotions_LemmaBAlt_gf_pow
-- name    : Formalism.MainNotions.LemmaBAlt.gf_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:36:00.961258+00:00
-- url     : https://prove2.me/theorems/6f4b2db6-1dd4-5ff3-8675-9e0688c2469b
-- title:
--   Lemma BAlt: gf pow
-- statement:
--   The Lemma BAlt construction uses the gf pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LatticeCountingFormula.lean#L25-L27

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

theorem Formalism.MainNotions.LemmaBAlt.gf_pow (hf : f ≠ 0) (x : GaloisField p f) (t : ℕ) : x ^ (p ^ (f * t)) = x := by sorry
