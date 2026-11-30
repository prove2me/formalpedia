-- Prove2me | Theorems.hex_4a.hex_a6.Thm_GlobalTheory_LatSplitPrime_exists_pos
-- name    : GlobalTheory.LatSplitPrime.exists_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:43:44.76091+00:00
-- url     : https://prove2.me/theorems/4aa6e1e4-6582-42a0-b9a4-bf61a257aaa2
-- title:
--   Lat Split Prime: exists pos
-- statement:
--   The Lat Split Prime construction uses the exists pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L81-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L81-L124

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem GlobalTheory.LatSplitPrime.exists_pos : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p k : ℕ) (G : Matrix (Fin r) (Fin r) E), k < p → p ≤ r → (∀ τ : E →+* ℂ, ∃ Q : Matrix (Fin r) (Fin r) ℂ, Q.det ≠ 0 ∧ FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) → ∀ (v : Fin k → Fin r → E) (m : Fin k → E), ∃ x : Fin r → E, ∀ τ : E →+* ℂ, 0 < (τ (FD.herm G x x - ∑ i, m i * (FD.herm G x (v i) * FD.herm G (v i) x))).re := by sorry
