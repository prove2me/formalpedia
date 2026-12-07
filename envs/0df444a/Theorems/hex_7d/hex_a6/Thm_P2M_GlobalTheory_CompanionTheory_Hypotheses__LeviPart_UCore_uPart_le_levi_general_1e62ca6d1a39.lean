-- Prove2me | Theorems.hex_7d.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_general_1e62ca6d1a39
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_general_1e62ca6d1a39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:56:49.582488+00:00
-- url     : https://prove2.me/theorems/7da6dc15-964a-5fa1-af54-74c2c661a7a4
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi general 1e62ca6d1a39: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi general 1e62ca6d1a39
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi general 1e62ca6d1a39 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore u Part le levi general 1e62ca6d1a39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L31-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviNormalizesUnipotentVariant.lean#L31-L45

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_general_1e62ca6d1a39 (X Y : Matrix (Fin n) (Fin r) E) (T : Finset (Fin r)) :
    uPart σ J X Y T ≤ levi σ J X Y T := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«uPart_le_levi_general» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_uPart_le_levi_general_1e62ca6d1a39
