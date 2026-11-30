-- Prove2me | Theorems.hex_bc.hex_f3.Thm_GlobalTheory_LatSplitPrime_exists_notMem
-- name    : GlobalTheory.LatSplitPrime.exists_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:45:57.155066+00:00
-- url     : https://prove2.me/theorems/bcf39213-1470-4657-84e5-577f589b990e
-- title:
--   Lat Split Prime: exists not Mem
-- statement:
--   The Lat Split Prime construction uses the exists not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L163-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L163-L203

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

theorem GlobalTheory.LatSplitPrime.exists_notMem : ∀ (O M : Type) [CommRing O] [IsDedekindDomain O] [AddCommGroup M] [Module O M] [Module.Finite O M] (σ : O →+* O) (h : M →ₗ[O] M →ₛₗ[σ] O) (q ρ n : O) (W : Submodule O M) (π : M →ₗ[O] M) (P : Ideal O), (∀ (a : O) (x : M), a • x = 0 → a = 0 ∨ x = 0) → P.IsMaximal → q ∈ P → q ≠ 0 → σ ρ = -ρ → 2 * ρ ∉ P → n ∉ P → W ≠ ⊥ → (∀ x, (∀ y, q ∣ h x y) → ∃ z, x = q • z) → (∀ x, π x ∈ W) → (∀ x ∈ W, π x = n • x) → (∀ x ∈ W, ∀ y, h x (π y) = n * h x y) → ∃ f ∈ W, h f f ∉ P := by sorry
