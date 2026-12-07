-- Prove2me | Theorems.hex_d8.hex_f7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_frameMat_isom_9ef020642395
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_frameMat_isom_9ef020642395
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:08:32.290476+00:00
-- url     : https://prove2.me/theorems/d8f7bbf7-3b8e-5373-9b7e-2036a9350b1b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice frame Mat isom 9ef020642395: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice frame Mat isom 9ef020642395
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice frame Mat isom 9ef020642395 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice frame Mat isom 9ef020642395 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameRankLeWittIndex.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameRankLeWittIndex.lean#L36-L38

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Definitions.hex_8d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameRankLeWittIndex
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_AutFunCompare_hT_col
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_eb.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_hT_col_4bd8d94ee6c5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb (hT_col)
open Formalism.UG (cT)
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_frameMat_isom_9ef020642395 (hι : HSpace.IsIsomEmb V' V ι) :
    cT (D.sp.cm.sig : D.host.E →+* D.host.E) (frameMat V V' ι) * V.gram * frameMat V V' ι = V'.gram := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«frameMat_isom» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_frameMat_isom_9ef020642395
