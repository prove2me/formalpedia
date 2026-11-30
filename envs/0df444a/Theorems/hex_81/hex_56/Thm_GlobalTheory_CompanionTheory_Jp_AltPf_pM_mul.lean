-- Prove2me | Theorems.hex_81.hex_56.Thm_GlobalTheory_CompanionTheory_Jp_AltPf_pM_mul
-- name    : GlobalTheory.CompanionTheory.Jp.AltPf.pM_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:53:41.732528+00:00
-- url     : https://prove2.me/theorems/81564d05-9136-5748-b85e-d17ae8afe939
-- title:
--   Alt Pf: p M mul
-- statement:
--   The Alt Pf construction uses the p M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L18-L21

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Jp.AltPf.pM_mul (a d a' d' : GL (Fin n) R) (b b' : Matrix (Fin n) (Fin n) R) :
    pM a d b * pM a' d' b' = pM (a * a') (d * d') (a.1 * b' + b * d'.1) := by sorry
