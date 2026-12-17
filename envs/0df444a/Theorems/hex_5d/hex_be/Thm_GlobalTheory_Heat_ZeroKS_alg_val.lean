-- Prove2me | Theorems.hex_5d.hex_be.Thm_GlobalTheory_Heat_ZeroKS_alg_val
-- name    : GlobalTheory.Heat.ZeroKS.alg_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:41:26.483255+00:00
-- url     : https://prove2.me/theorems/5dbe3682-613f-5d5f-be84-8fce953dbeb0
-- title:
--   Zero KS: alg val
-- statement:
--   The Zero KS construction uses the alg val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerRelationZeroDerivationOfShifted.lean#L49-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerRelationZeroDerivationOfShifted.lean#L49-L78

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_23.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldExtendingAffineDerivation
import Definitions.hex_e4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageNonemptyOpenOfPointValueInjectiveStatement
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_7c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFieldFollowsDerivationOnSmallerOpenAtFieldStatement
import Definitions.hex_d2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPowerValueChartChangeByTransitionPowStatement
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionUnitPointValueCocycleStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRelationZeroDerivationOfShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.ZeroKS

theorem GlobalTheory.Heat.ZeroKS.alg_val {F : Type} [Field F] {n : ℕ} (δ : Fin n → Derivation ℤ F F) (lam' : Fin n → Fin n → F) (k : ℕ)
    (hk : (k : F) ≠ 0) (G S : F) (hG : G ≠ 0) (hS : S ≠ 0) (y0 x : F) :
    y0 - (k : F)⁻¹ * ∑ a, ∑ e, lam' a e * (δ a (G ^ k * S) / (G ^ k * S)) * δ e x +
      ∑ e, ((k : F)⁻¹ * ∑ a, lam' a e * δ a S * S⁻¹) * δ e x =
    y0 - ∑ a, ∑ e, lam' a e * (δ a G / G) * δ e x := by sorry
