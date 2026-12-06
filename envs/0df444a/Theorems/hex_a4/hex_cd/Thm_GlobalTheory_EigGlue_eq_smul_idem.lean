-- Prove2me | Theorems.hex_a4.hex_cd.Thm_GlobalTheory_EigGlue_eq_smul_idem
-- name    : GlobalTheory.EigGlue.eq_smul_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:28.544788+00:00
-- url     : https://prove2.me/theorems/a4cd7656-ff60-5ef9-b6d6-d1faf6863001
-- title:
--   Eig Glue: eq smul idem
-- statement:
--   The Eig Glue construction uses the eq smul idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointTraceDual.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointTraceDual.lean#L16-L32

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigGlue
variable {O R ι : Type} [CommRing O] [Field R] [DecidableEq ι] {σ : ι → O →+* R}

theorem GlobalTheory.EigGlue.eq_smul_idem (h : IsSplitting σ) (i : ι) (z : R ⊗[ℤ] O)
    (hz : ∀ a, (1 ⊗ₜ a) * z = σ i a • z) : z = splitMap σ z i • idem h i := by sorry
