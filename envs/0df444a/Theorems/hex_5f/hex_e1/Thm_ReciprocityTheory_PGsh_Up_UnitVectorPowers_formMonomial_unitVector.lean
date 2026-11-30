-- Prove2me | Theorems.hex_5f.hex_e1.Thm_ReciprocityTheory_PGsh_Up_UnitVectorPowers_formMonomial_unitVector
-- name    : ReciprocityTheory.PGsh.Up.UnitVectorPowers.formMonomial_unitVector
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T11:07:47.03509+00:00
-- url     : https://prove2.me/theorems/5fe10b98-718f-4768-aa62-f1765499cade
-- title:
--   Unit Vector Powers: form Monomial unit Vector
-- statement:
--   The Unit Vector Powers construction uses the form Monomial unit Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FormMonomialUnitVector.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/FormMonomialUnitVector.lean#L49-L57

import Definitions.hex_65.hex_54.Def_ReciprocityTheory_DualLattices_ProdPowUnitVectorVal
import Definitions.hex_98.hex_e7.Def_ReciprocityTheory_DualLattices_FormMonomialUnitVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.UnitVectorPowers
open ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up.FrobeniusValuationMatrix
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}
variable [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) p]

theorem ReciprocityTheory.PGsh.Up.UnitVectorPowers.formMonomial_unitVector (D : Lifts H U X) (l : Ix g) (y : Nb p g) :
    monF (Lk D) (e1 l) y = lam (Lk D) l y := by sorry
