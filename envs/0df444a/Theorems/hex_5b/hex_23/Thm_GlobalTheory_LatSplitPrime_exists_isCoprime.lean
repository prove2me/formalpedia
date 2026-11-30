-- Prove2me | Theorems.hex_5b.hex_23.Thm_GlobalTheory_LatSplitPrime_exists_isCoprime
-- name    : GlobalTheory.LatSplitPrime.exists_isCoprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:44:12.000858+00:00
-- url     : https://prove2.me/theorems/5b23ede1-bd3b-4598-926f-336526748933
-- title:
--   Lat Split Prime: exists is Coprime
-- statement:
--   The Lat Split Prime construction uses the exists is Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L205-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLatticeSplitIndexPrimeTo.lean#L205-L270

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

theorem GlobalTheory.LatSplitPrime.exists_isCoprime : ∀ (O M : Type) [CommRing O] [IsDedekindDomain O] [AddCommGroup M] [Module O M] (σ : O →+* O) (h : M →ₗ[O] M →ₛₗ[σ] O) (q : O) (W : Submodule O M), q ≠ 0 → (∀ a, σ (σ a) = a) → (∀ x, σ (h x x) = h x x) → (∀ P : Ideal O, P.IsMaximal → q ∈ P → ∃ f ∈ W, h f f ∉ P) → ∃ f ∈ W, IsCoprime (h f f) q := by sorry
