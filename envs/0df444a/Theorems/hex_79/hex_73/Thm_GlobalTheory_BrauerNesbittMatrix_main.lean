-- Prove2me | Theorems.hex_79.hex_73.Thm_GlobalTheory_BrauerNesbittMatrix_main
-- name    : GlobalTheory.BrauerNesbittMatrix.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:22:18.805546+00:00
-- url     : https://prove2.me/theorems/7973bd57-2941-40c4-bbd1-f030e7c30a4a
-- title:
--   Brauer Nesbitt Matrix: main
-- statement:
--   The Brauer Nesbitt Matrix construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittSemisimpleMatrixRepresentations.lean#L41-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BrauerNesbittSemisimpleMatrixRepresentations.lean#L41-L59

import Mathlib
import Definitions.hex_ec.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqBindersStatement
import Definitions.hex_dd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyMonoidAlgebraLiftEqOfCharpolyEqStatement
import Definitions.hex_69.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittSemisimpleMatrixRepresentations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.BrauerNesbittMatrix

theorem GlobalTheory.BrauerNesbittMatrix.main : ∀ {k G : Type} [Field k] [Group G] (n : ℕ) (ρ σ : G →* Matrix (Fin n) (Fin n) k), (∀ W : Submodule k (Fin n → k), (∀ g, ∀ v ∈ W, (ρ g).mulVec v ∈ W) → ∃ W', IsCompl W W' ∧ ∀ g, ∀ v ∈ W', (ρ g).mulVec v ∈ W') → (∀ W : Submodule k (Fin n → k), (∀ g, ∀ v ∈ W, (σ g).mulVec v ∈ W) → ∃ W', IsCompl W W' ∧ ∀ g, ∀ v ∈ W', (σ g).mulVec v ∈ W') → (∀ g, (ρ g).charpoly = (σ g).charpoly) → ∃ P : GL (Fin n) k, ∀ g, (P : Matrix (Fin n) (Fin n) k) * ρ g = σ g * P := by sorry
