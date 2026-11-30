-- Prove2me | Theorems.hex_64.hex_19.Thm_GlobalTheory_LatSplitPrime_exists_proj
-- name    : GlobalTheory.LatSplitPrime.exists_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:24:49.856166+00:00
-- url     : https://prove2.me/theorems/6419ed58-0eb6-4816-9a34-3f7e76755062
-- title:
--   Lat Split Prime: exists proj
-- statement:
--   The Lat Split Prime construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L282-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L282-L297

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
variable {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {σ : O →+* O} (h : M →ₗ[O] M →ₛₗ[σ] O)

theorem GlobalTheory.LatSplitPrime.exists_proj {k : ℕ} (v : Fin k → M) (m : Fin k → O) (n : O) (hn : σ n = n)
    (ho : ∀ i j, i ≠ j → h (v i) (v j) = 0) (hm : ∀ i, m i * h (v i) (v i) = n) :
    ∃ π : M →ₗ[O] M, (∀ x, π x = n • x - ∑ i, (m i * h x (v i)) • v i) ∧ (∀ x, π x ∈ perp h v) ∧
      (∀ x ∈ perp h v, π x = n • x) ∧ ∀ x ∈ perp h v, ∀ y, h x (π y) = n * h x y := by sorry
