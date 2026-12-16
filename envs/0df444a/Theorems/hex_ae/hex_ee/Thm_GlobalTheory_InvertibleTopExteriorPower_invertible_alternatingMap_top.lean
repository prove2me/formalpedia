-- Prove2me | Theorems.hex_ae.hex_ee.Thm_GlobalTheory_InvertibleTopExteriorPower_invertible_alternatingMap_top
-- name    : GlobalTheory.InvertibleTopExteriorPower.invertible_alternatingMap_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:06.256619+00:00
-- url     : https://prove2.me/theorems/aeee4c5b-b2b6-5f71-9121-ec7cd97dc79b
-- title:
--   Invertible Top Exterior Power: invertible alternating Map top
-- statement:
--   The Invertible Top Exterior Power construction uses the invertible alternating Map top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopExteriorDualInvertible.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopExteriorDualInvertible.lean#L56-L62

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_03.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.RealMult.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvertibleTopExteriorPower

theorem GlobalTheory.InvertibleTopExteriorPower.invertible_alternatingMap_top : ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] (n : ℕ),
    (∀ p, Module.rankAtStalk (R := R) M p = n) → Module.Invertible R (M [⋀^Fin n]→ₗ[R] R) := by sorry
