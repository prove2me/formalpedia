-- Prove2me | Theorems.hex_49.hex_4a.Thm_GlobalTheory_capelli_tm_sub_eq
-- name    : GlobalTheory.capelli_tm_sub_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:39.656487+00:00
-- url     : https://prove2.me/theorems/494a1a6b-1038-5cbc-bfbb-24a371180c90
-- title:
--   Global Theory: capelli tm sub eq
-- statement:
--   The Global Theory construction uses the capelli tm sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneLeft.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleRankOneLeft.lean#L12-L16

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_31.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixCompletionFirstColumnStatement
import Definitions.hex_1d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConjStatement
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPolyStatement
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleRankOneLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open GlobalTheory

theorem GlobalTheory.capelli_tm_sub_eq {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ} (E : Fin n → Fin n → A) (w x : ℂ)
    (a b : Fin n) :
    Formalism.REAL.Tm E (w - x) a b = w • (if a = b then (1 : A) else 0) + Formalism.REAL.Tm E (-x) a b := by sorry
