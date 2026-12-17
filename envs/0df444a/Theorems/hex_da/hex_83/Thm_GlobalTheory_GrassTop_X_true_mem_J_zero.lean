-- Prove2me | Theorems.hex_da.hex_83.Thm_GlobalTheory_GrassTop_X_true_mem_J_zero
-- name    : GlobalTheory.GrassTop.X_true_mem_J_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:43.996546+00:00
-- url     : https://prove2.me/theorems/da83fd31-859f-5ed1-bf03-1875201350e9
-- title:
--   Grass Top: X true mem J zero
-- statement:
--   The Grass Top construction uses the X true mem J zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L69-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemGrassmannianRelationIdealSupMonomialSpan.lean#L69-L79

import Mathlib
import Definitions.hex_78.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RenVar
import Definitions.hex_16.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemGrassmannianRelationIdealSupMonomialSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GrassTop

theorem GlobalTheory.GrassTop.X_true_mem_J_zero {p k : ℕ} (hk : 1 ≤ k) : (X (true, k) : MvPolynomial (Bool × ℕ) ℝ) ∈ J p 0 := by sorry
