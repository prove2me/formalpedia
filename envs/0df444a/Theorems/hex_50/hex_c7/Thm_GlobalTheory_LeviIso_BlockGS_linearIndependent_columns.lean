-- Prove2me | Theorems.hex_50.hex_c7.Thm_GlobalTheory_LeviIso_BlockGS_linearIndependent_columns
-- name    : GlobalTheory.LeviIso.BlockGS.linearIndependent_columns
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:51.206132+00:00
-- url     : https://prove2.me/theorems/50c7d1ec-fb00-5ade-9df8-e1f9bb2b2602
-- title:
--   Block GS: linear Independent columns
-- statement:
--   The Block GS construction uses the linear Independent columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalTriangular.lean#L40-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalTriangular.lean#L40-L63

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_06.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.BlockGS

theorem GlobalTheory.LeviIso.BlockGS.linearIndependent_columns (n a : ℕ) (j : Fin a → ℕ)
    (A : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (C : ∀ i, Matrix (Fin (j i)) (Fin n) ℂ)
    (h1 : ∀ i, C i * A i = 1) (h0 : ∀ i k, i ≠ k → C i * A k = 0) :
    LinearIndependent ℂ (fun x : (Σ i, Fin (j i)) =>
      (WithLp.toLp 2 (fun r => A x.1 r x.2) : EuclideanSpace ℂ (Fin n))) := by sorry
