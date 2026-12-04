-- Prove2me | Theorems.hex_4a.hex_73.Thm_PositivityTheory_SiegelWeilFormula_GReal_gramX_eq
-- name    : PositivityTheory.SiegelWeilFormula.GReal.gramX_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:54:09.334837+00:00
-- url     : https://prove2.me/theorems/4a737b58-824b-5091-a32b-d4288d23bfb2
-- title:
--   GReal: gram X eq
-- statement:
--   The GReal construction uses the gram X eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/PsiNegTrPairGen.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/RealGaussianTraces/PsiNegTrPairGen.lean#L61-L70

import Definitions.hex_83.hex_2f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_TraceAdd
import Definitions.hex_ea.hex_73.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_PsiNegTrPairGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.SiegelWeilFormula.GReal.gramX_eq {m n : ℕ} (ε : Fin m → Bool) (x : Matrix (Fin m) (Fin n) ℂ) :
    gramX ε x = xᴴ * Matrix.diagonal (sgn ε) * x := by sorry
