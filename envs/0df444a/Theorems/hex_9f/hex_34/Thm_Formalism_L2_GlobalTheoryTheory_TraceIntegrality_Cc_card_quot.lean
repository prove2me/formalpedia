-- Prove2me | Theorems.hex_9f.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_card_quot
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.card_quot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:05:27.09017+00:00
-- url     : https://prove2.me/theorems/9f34d325-5ffe-5c08-848e-857d4ea5f762
-- title:
--   Cc: card quot
-- statement:
--   The Cc construction uses the card quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PCoordQ.lean#L52-L68

import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_52.hex_93.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HadamardUnitDiagonalDetLeOne
import Definitions.hex_7a.hex_a1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordQ
import Theorems.hex_87.hex_24.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_card_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Cc.card_quot {n : ℕ} (Gm : Matrix (Fin n) (Fin n) (𝓞 E)) (h : Gm.det ≠ 0) :
    Nat.card ((Fin n → 𝓞 E) ⧸ LinearMap.range (Matrix.mulVecLin Gm)) = (Algebra.norm ℤ Gm.det).natAbs := by sorry
