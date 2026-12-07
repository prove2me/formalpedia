-- Prove2me | Theorems.hex_6b.hex_29.Thm_GlobalTheory_ThK_LineDec_isRealLine_component
-- name    : GlobalTheory.ThK.LineDec.isRealLine_component
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:52:29.192177+00:00
-- url     : https://prove2.me/theorems/6b29b20b-b4a2-59d4-9c97-5b584e2fe508
-- title:
--   Line Dec: is Real Line component
-- statement:
--   The Line Dec construction uses the is Real Line component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineFactorAsProductLines.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealLineFactorAsProductLines.lean#L30-L39

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_2a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixOneParameterGroupEqExpOfContinuous
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
import Definitions.hex_4a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineFactorAsProductLines
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LineDec

theorem GlobalTheory.ThK.LineDec.isRealLine_component {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (g : ℝ → GAd σ J)
    (hc : Continuous g) (h0 : g 0 = 1) (hm : ∀ s t, g (s + t) = g s * g t) (w : InfinitePlace F) :
    IsRealLine σ J fun t => embArch σ J w (projArch σ J w (g t)) := by sorry
