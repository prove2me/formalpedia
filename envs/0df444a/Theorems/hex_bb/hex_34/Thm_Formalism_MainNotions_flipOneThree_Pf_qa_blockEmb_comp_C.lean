-- Prove2me | Theorems.hex_bb.hex_34.Thm_Formalism_MainNotions_flipOneThree_Pf_qa_blockEmb_comp_C
-- name    : Formalism.MainNotions.flipOneThree.Pf.qa_blockEmb_comp_C
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:01:43.431585+00:00
-- url     : https://prove2.me/theorems/bb347798-8c82-5063-b295-ec89ad420209
-- title:
--   Pf: qa block Emb comp C
-- statement:
--   The Pf construction uses the qa block Emb comp C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L105-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/BlockSubstitutionBlockEmb.lean#L105-L106

import Definitions.hex_00.hex_e1.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_QaWeightRowInd
import Definitions.hex_d5.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_BlockSubstitutionBlockEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {K : Type} [Field K] {r : ℕ}

theorem Formalism.MainNotions.flipOneThree.Pf.qa_blockEmb_comp_C (b : Bool) :
    ((blockEmb K (k := r) (n := r) b).toRingHom).comp C = (C : K →+* MvPolynomial (Bool × (Fin r × Fin r)) K) := by sorry
