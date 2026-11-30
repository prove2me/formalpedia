-- Prove2me | Theorems.hex_6f.hex_0e.Thm_ReciprocityTheory_PGsh_Up_UnitVectorPowers_liftScalePow_unitVector
-- name    : ReciprocityTheory.PGsh.Up.UnitVectorPowers.liftScalePow_unitVector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T11:06:51.312302+00:00
-- url     : https://prove2.me/theorems/6f0e9ac3-e5e9-5b2f-ade3-10a32e6bdfcf
-- title:
--   Unit Vector Powers: lift Scale Pow unit Vector
-- statement:
--   The Unit Vector Powers construction uses the lift Scale Pow unit Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ProdPowUnitVectorVal.lean#L46-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ProdPowUnitVectorVal.lean#L46-L47

import Definitions.hex_2e.hex_02.Def_ReciprocityTheory_DualLattices_LiftMonomialDeterminantStatementHolds
import Definitions.hex_65.hex_54.Def_ReciprocityTheory_DualLattices_ProdPowUnitVectorVal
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

theorem ReciprocityTheory.PGsh.Up.UnitVectorPowers.liftScalePow_unitVector (D : Lifts H U X) (l : Ix g) : epow D (e1 (p := p) l) = D.ε l := by sorry
