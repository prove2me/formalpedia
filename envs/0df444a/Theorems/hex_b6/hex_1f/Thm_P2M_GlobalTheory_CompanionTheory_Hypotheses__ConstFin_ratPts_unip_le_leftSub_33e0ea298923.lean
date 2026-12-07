-- Prove2me | Theorems.hex_b6.hex_1f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_ratPts_unip_le_leftSub_33e0ea298923
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_ratPts_unip_le_leftSub_33e0ea298923
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:03:04.752572+00:00
-- url     : https://prove2.me/theorems/b61f01af-1e0c-5fab-a8f8-c20d35dac6ad
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Const Fin rat Pts unip le left Sub 33e0ea298923: P2 M Global Theory Companion Theory Hypotheses  Const Fin rat Pts unip le left Sub 33e0ea298923
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Const Fin rat Pts unip le left Sub 33e0ea298923 construction uses the P2 M Global Theory Companion Theory Hypotheses  Const Fin rat Pts unip le left Sub 33e0ea298923 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RationalUnipotentLeParabolic.lean#L18-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RationalUnipotentLeParabolic.lean#L18-L69

import Mathlib
import Definitions.hex_be.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemFormsOnOfMemSpan
import Definitions.hex_3d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAlongSubset
import Definitions.hex_07.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviDecompositionGradedIsotropicFlag
import Definitions.hex_f8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StdParEqFlag
import Definitions.hex_5f.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RationalUnipotentLeParabolic
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_ratPts_unip_le_leftSub_33e0ea298923 : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E),
    GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ S T : Finset (Fin m), S ⊆ T →
      GQ V ⊓ unip D.sp.cm.sig V.gram X T ≤ leftSub V X Y S := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«ConstFin».«ratPts_unip_le_leftSub» := P2M_GlobalTheory_CompanionTheory_Hypotheses__ConstFin_ratPts_unip_le_leftSub_33e0ea298923
