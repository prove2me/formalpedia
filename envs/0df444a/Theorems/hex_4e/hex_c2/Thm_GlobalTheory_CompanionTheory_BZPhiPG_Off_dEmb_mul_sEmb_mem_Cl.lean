-- Prove2me | Theorems.hex_4e.hex_c2.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Off_dEmb_mul_sEmb_mem_Cl
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.Off.dEmb_mul_sEmb_mem_Cl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:32:05.61098+00:00
-- url     : https://prove2.me/theorems/4ec26b78-8306-538d-a88e-cf863b7f470f
-- title:
--   Off: d Emb mul s Emb mem Cl
-- statement:
--   The Off construction uses the d Emb mul s Emb mem Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationVanishingOnOpen.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationVanishingOnOpen.lean#L35-L56

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_7c.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationVanishingOnOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Off
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.Off.dEmb_mul_sEmb_mem_Cl (i t : ℕ) (d : Fin (t + 1) → k) (m : Mir k ((i + 1) + t)) :
    dEmb k i t d * sEmb k _ m ∈ Cl k i t := by sorry
