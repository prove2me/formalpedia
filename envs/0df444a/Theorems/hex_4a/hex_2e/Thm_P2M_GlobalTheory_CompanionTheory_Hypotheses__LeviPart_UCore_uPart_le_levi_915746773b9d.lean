-- Prove2me | Theorems.hex_4a.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_915746773b9d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_915746773b9d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:57:20.266683+00:00
-- url     : https://prove2.me/theorems/4a2ec968-c773-5970-822b-eb17ecf542e0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi 915746773b9d: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi 915746773b9d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi 915746773b9d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi 915746773b9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L49-L52

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_915746773b9d : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E) (T : Finset (Fin m)),
    uPart D.sp.cm.sig V.gram X Y T ≤ levi D.sp.cm.sig V.gram X Y T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«uPart_le_levi» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_915746773b9d
