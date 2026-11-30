-- Prove2me | Theorems.hex_78.hex_06.Thm_P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
-- name    : P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:23:46.477113+00:00
-- url     : https://prove2.me/theorems/7806e89d-1a6d-4272-b086-afac1b940f2b
-- title:
--   P2 M Global Theory Cris Small Descent exists pow mul eq zero  9da49edfb194: P2 M Global Theory Cris Small Descent exists pow mul eq zero  9da49edfb194
-- statement:
--   The P2 M Global Theory Cris Small Descent exists pow mul eq zero  9da49edfb194 construction uses the P2 M Global Theory Cris Small Descent exists pow mul eq zero  9da49edfb194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L138-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallDescentH1Surjective.lean#L138-L143

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}

theorem P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194 {T : Thick κ s} {ι : Type} [Finite ι] (x n : ι → T.B)
    (h : ∀ i (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ (x i)) → a.φ (n i) = 0) :
    ∃ M : ℕ, ∀ i, x i ^ M * n i = 0 := by sorry

alias «GlobalTheory».«Cris».«SmallDescent».«exists_pow_mul_eq_zero'» := P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
