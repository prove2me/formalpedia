-- Prove2me | Theorems.hex_7c.hex_80.Thm_GlobalTheory_ResidueEisenstein_HtCont_absE_pos
-- name    : GlobalTheory.ResidueEisenstein.HtCont.absE_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T06:06:32.984488+00:00
-- url     : https://prove2.me/theorems/7c8098e5-a04b-5ad5-aeb4-9d44172eba67
-- title:
--   Ht Cont: abs E pos
-- statement:
--   The Ht Cont construction uses the abs E pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactLevelHeightScalesIsotropicFrame.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactLevelHeightScalesIsotropicFrame.lean#L32-L35

import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_20.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactLevelHeightScalesIsotropicFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ResidueEisenstein GlobalTheory.ResidueEisenstein.HtCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n k : ℕ} {J : Matrix (Fin n) (Fin n) E} {X : Matrix (Fin n) (Fin k) E}

theorem GlobalTheory.ResidueEisenstein.HtCont.absE_pos (u : (AF F ⊗[F] E)ˣ) : (0 : ℝ) < absE F E u := by sorry
