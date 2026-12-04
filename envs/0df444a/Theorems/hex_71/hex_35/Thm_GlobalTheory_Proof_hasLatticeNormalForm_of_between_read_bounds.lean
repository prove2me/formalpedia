-- Prove2me | Theorems.hex_71.hex_35.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_read_bounds
-- name    : GlobalTheory.Proof.hasLatticeNormalForm_of_between.read_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:31:11.274478+00:00
-- url     : https://prove2.me/theorems/7135c22f-0ca1-5bd4-9f9b-055cc8902a98
-- title:
--   has Lattice Normal Form of between: read bounds
-- statement:
--   The has Lattice Normal Form of between construction uses the read bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L25-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L25-L59

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_3c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormBoundsUnfolding
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetween
import Theorems.hex_61.hex_04.Thm_GlobalTheory_T_normal_form_bounds_unfolding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.hasLatticeNormalForm_of_between
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm GlobalTheory.Proof.normal_form_bounds_unfolding
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n c : ℕ}

theorem GlobalTheory.Proof.hasLatticeNormalForm_of_between.read_bounds (P : HeightOneSpectrum (𝓞 E)) (j : ℕ) (h ρ : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E))
    (e : Fin c → ℤ) (z : Fin n → E) (hρ : ρ ∈ Loc.R1 E n c) (h1 : IntHom P h.symm.toLinearMap)
    (h2 : IntHom P (((qOf P : E) ^ j) • h.toLinearMap)) (hL : (ρ * h) '' {v | IntV P v} = nfLat P n c e z) :
    (∀ i, -(j : ℤ) ≤ e i ∧ e i ≤ 0) ∧ (1 ≤ c → IntV P z) := by sorry
