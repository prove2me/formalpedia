-- Prove2me | Theorems.hex_9a.hex_4e.Thm_ReciprocityTheory_PGsh_Up_FrobeniusValuationMatrix_uR_spec
-- name    : ReciprocityTheory.PGsh.Up.FrobeniusValuationMatrix.uR_spec
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:35:54.378712+00:00
-- url     : https://prove2.me/theorems/9a4e8d79-8ada-4d0a-a5c2-11fb59427f09
-- title:
--   Frobenius Valuation Matrix: u R spec
-- statement:
--   The Frobenius Valuation Matrix construction uses the u R spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/LiftMonomialDeterminantStatementHolds.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/LiftMonomialDeterminantStatementHolds.lean#L21-L23

import Definitions.hex_56.hex_7e.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatement
import Definitions.hex_42.hex_1c.Def_ReciprocityTheory_DualLattices_ProdEraseUpdate
import Definitions.hex_44.hex_2b.Def_ReciprocityTheory_DualLattices_IsLocalOfIntegers
import Definitions.hex_2e.hex_02.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatementHolds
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
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.FrobeniusValuationMatrix
open ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.L2
variable {p : ℕ} [Fact p.Prime] {g : ℕ} {C : Type} [Field C] {v : Valuation C NNReal} {R : Type}
  [CommRing R] [Algebra R C] [Algebra ℤ_[p] R] {O : Type} [CommRing O] [Algebra ℤ_[p] O]
  {σ : O ≃ₐ[ℤ_[p]] O} {cp : R} {H : HodgeTateDatum p g v R O σ cp} {U : UnramData p g v R O σ cp H}
  {X : Fin U.m → NNReal}

theorem ReciprocityTheory.PGsh.Up.FrobeniusValuationMatrix.uR_spec (hv : v.Integers R) (D : Lifts H U X) (j : Ix g) (y : Nb p g) :
    algebraMap R C (uR hv D j y) = D.u j y := by sorry
