-- Prove2me | Theorems.hex_c5.hex_dc.Thm_GlobalTheory_RealLineInf_realLine_mem_infPts
-- name    : GlobalTheory.RealLineInf.realLine_mem_infPts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:55:19.670349+00:00
-- url     : https://prove2.me/theorems/c5dccbf7-1a5b-5905-b8be-164931161779
-- title:
--   Real Line Inf: real Line mem inf Pts
-- statement:
--   The Real Line Inf construction uses the real Line mem inf Pts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineMemInfPoints.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineMemInfPoints.lean#L6-L12

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_53.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineMemInfPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.RealLineInf

theorem GlobalTheory.RealLineInf.realLine_mem_infPts : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (β : ℝ → GAd σ J), IsRealLine σ J β → ∀ t, β t ∈ infPts σ J := by sorry
