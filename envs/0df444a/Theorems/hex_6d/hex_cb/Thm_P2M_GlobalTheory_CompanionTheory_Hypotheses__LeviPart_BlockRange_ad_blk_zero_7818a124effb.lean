-- Prove2me | Theorems.hex_6d.hex_cb.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_zero_7818a124effb
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_zero_7818a124effb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:02:00.909286+00:00
-- url     : https://prove2.me/theorems/6dcb50c4-3acd-560c-8017-00cc13d9b84f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad blk zero 7818a124effb: P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad blk zero 7818a124effb
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad blk zero 7818a124effb construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Block Range ad blk zero 7818a124effb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L205-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitaryAdelicUnipotentLift.lean#L205-L209

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_zero_7818a124effb (h : l + d ≤ r) {Z W : Matrix (Fin n) (Fin r) E} (e : Formalism.UG.cT (σ : E →+* E) Z * J * W = 0) :
    adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Z) * J) * adMat F (GlobalTheory.BlockForms.blkCols h W) = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«BlockRange».«ad_blk_zero» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_ad_blk_zero_7818a124effb
