-- Prove2me | Theorems.hex_a3.hex_21.Thm_GlobalTheory_Proof_hasLatticeNormalForm_of_between_nf_of_between
-- name    : GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:30:51.900286+00:00
-- url     : https://prove2.me/theorems/a321a6fb-6bac-5019-8a19-6422f45c382b
-- title:
--   has Lattice Normal Form of between: nf of between
-- statement:
--   The has Lattice Normal Form of between construction uses the nf of between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasLatticeNormalFormOfBetween.lean#L68-L73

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

theorem GlobalTheory.Proof.hasLatticeNormalForm_of_between.nf_of_between : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∉ Pr.vGs → ∀ (h ρ : AutY X R j) (e : Fin (cOf R j) → ℤ) (z : Sp X.E (R.N j)), ρ ∈ Loc.R1 X.E (R.N j) (cOf R j) → Between j P h → (ρ * h) '' {v | IntV P v} = GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.nfLat P (R.N j) (cOf R j) e z → GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm.NF Pr j P (ρ * h) := by sorry
