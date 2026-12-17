-- Prove2me | Theorems.hex_c2.hex_f8.Thm_GlobalTheory_AV_AbVar_galois_iff_frob
-- name    : GlobalTheory.AV.AbVar.galois_iff_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:38.673095+00:00
-- url     : https://prove2.me/theorems/c2f89061-0df3-51e3-b9fb-d17c8e2d0609
-- title:
--   Ab Var: galois iff frob
-- statement:
--   The Ab Var construction uses the galois iff frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantIffFrobeniusCommute.lean#L175-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisEquivariantIffFrobeniusCommute.lean#L175-L178

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_65.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTateGaloisActionStatement
import Definitions.hex_00.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsFixedFrobeniusPowerStatement
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TlLevSurjKer
import Definitions.hex_de.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleFreeFinrankTwoMulDim
import Definitions.hex_57.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisEquivariantIffFrobeniusCommute
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar

theorem GlobalTheory.AV.AbVar.galois_iff_frob : ∀ (K : Type) [Field K] [Fintype K] (l : ℕ) [Fact l.Prime], (l : K) ≠ 0 → ∀ (A B : AbVar K), (∀ φ : Tl l A →ₗ[ℤ_[l]] Tl l B, φ ∈ galHomT l A B ↔ φ ∘ₗ tend l A (frob A) = tend l B (frob B) ∘ₗ φ) ∧ (∀ φ : Vl l A →ₗ[ℚ_[l]] Vl l B, φ ∈ galHomV l A B ↔ φ ∘ₗ vend l A (toEnd0 A (frob A)) = vend l B (toEnd0 B (frob B)) ∘ₗ φ) ∧ (∀ W : Submodule ℤ_[l] (Tl l A), (∀ t ∈ W, tend l A (frob A) t ∈ W) → ∀ (σ : Gal K), ∀ t ∈ W, galT l A σ t ∈ W) ∧ ∀ W : Submodule ℚ_[l] (Vl l A), (∀ t ∈ W, vend l A (toEnd0 A (frob A)) t ∈ W) → ∀ (σ : Gal K), ∀ t ∈ W, galV l A σ t ∈ W := by sorry
