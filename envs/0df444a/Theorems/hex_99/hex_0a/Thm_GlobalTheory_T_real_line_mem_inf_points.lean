-- Prove2me | Theorems.hex_99.hex_0a.Thm_GlobalTheory_T_real_line_mem_inf_points
-- name    : GlobalTheory.T.real_line_mem_inf_points
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:48.543888+00:00
-- url     : https://prove2.me/theorems/990a30d9-d250-5711-bbea-2b0ededfabf8
-- title:
--   T: real line mem inf points
-- statement:
--   The T construction uses the real line mem inf points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineMemInfPointsStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineMemInfPointsStatement.lean#L6-L8

import Mathlib
import Definitions.hex_53.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineMemInfPoints
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineMemInfPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.real_line_mem_inf_points : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (β : ℝ → GAd σ J), IsRealLine σ J β → ∀ t, β t ∈ infPts σ J := by sorry
