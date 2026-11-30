-- Prove2me | Theorems.hex_be.hex_98.Thm_Formalism_L2_Th1_F2_thetaTranslationOperator_apply
-- name    : Formalism.L2.Th1.F2.thetaTranslationOperator_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:48:53.387054+00:00
-- url     : https://prove2.me/theorems/be98837b-6281-592c-bfe3-0fe7fedcb516
-- title:
--   F2: theta Translation Operator apply
-- statement:
--   The F2 construction uses the theta Translation Operator apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/ThetaTranslationOperatorApply.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/ThetaTranslationOperatorApply.lean#L49-L51

import Definitions.hex_2b.hex_b8.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsTwoTorsionOffKernels
import Definitions.hex_40.hex_79.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_QuasiPeriodConstUnique
import Definitions.hex_9e.hex_1a.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_ThetaTranslationOperatorApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F2
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions

theorem Formalism.L2.Th1.F2.thetaTranslationOperator_apply (L : PeriodPair) (x : ℂ) (G : ℂ → ℂ) (z : ℂ) : U1 L.lattice.toAddSubgroup x G z = F.opU L x G z := by sorry
