-- Prove2me | Theorems.hex_7d.hex_f6.Thm_GlobalTheory_ValConstOfPowEq_val_of_isCoord
-- name    : GlobalTheory.ValConstOfPowEq.val_of_isCoord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:21:49.439545+00:00
-- url     : https://prove2.me/theorems/7df6386c-1e69-5663-b2c4-4363388e376d
-- title:
--   Val Const Of Pow Eq: val of is Coord
-- statement:
--   The Val Const Of Pow Eq construction uses the val of is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L270-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationConstantOfPowerEq.lean#L270-L316

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}

theorem GlobalTheory.ValConstOfPowEq.val_of_isCoord {R C Γ₀ : Type} [CommRing R] [Field C] [Algebra R C]
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation C Γ₀} (hv : v.Integers R)
    (ϖ : O) (hϖ : Irreducible ϖ) (D : LB Z) (sig : (D.pull (genericι f)).Gen)
    (M : ℕ) (n : ℤ) (gen : (lbPow D M).Gen) (hpow : PowEq f ϖ hϖ D sig M n gen)
    (φ : O →+* R) (ybar : Spec (.of R) ⟶ Z) (hf : ybar ≫ f = Spec.map (CommRingCat.ofHom φ))
    (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) (e : (D.pull ybar).Gen) (c : Cˣ)
    (hc : IsCoord f D sig ybar y e c) :
    v (c : C) ^ M = v (algebraMap R C (φ ϖ)) ^ n := by sorry
