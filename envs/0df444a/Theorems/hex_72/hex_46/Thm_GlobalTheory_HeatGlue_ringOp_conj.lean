-- Prove2me | Theorems.hex_72.hex_46.Thm_GlobalTheory_HeatGlue_ringOp_conj
-- name    : GlobalTheory.HeatGlue.ringOp_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:57.787349+00:00
-- url     : https://prove2.me/theorems/7246eca3-8fa7-5ce8-b50a-9c6538585043
-- title:
--   Heat Glue: ring Op conj
-- statement:
--   The Heat Glue construction uses the ring Op conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantHeatOperatorOfSymmetricRelat.lean#L80-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTorusInvariantHeatOperatorOfSymmetricRelat.lean#L80-L102

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_3c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldConstFnEqZeroStatement
import Definitions.hex_e9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantVectorFieldPreservesRaynaudTorusWeightStatement
import Definitions.hex_db.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusWeightScalarZeroCharacterEqOneStatement
import Definitions.hex_b8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusInvariantHeatOperatorOfSymmetricRelat
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HeatGlue
variable {Ω : Type} [CommRing Ω]

theorem GlobalTheory.HeatGlue.ringOp_conj {n : ℕ} {d : Ω → Ω} {dd : Fin n → Ω → Ω} (hd : IsDer d) (hdd : ∀ a, IsDer (dd a))
    {Θ : Matrix (Fin n) (Fin n) Ω} (hΘ : ∀ a b, Θ a b = Θ b a) (u : Fin n → Ω) (p p' : Ω) {g gi : Ω} (hg : g * gi = 1)
    (k : ℕ) (f : Ω) :
    ringOp d dd Θ u p p' k (g ^ k * f) =
      g ^ k * (ringOp d dd Θ u p p' k f - 2 * k * ∑ a, ∑ b, Θ a b * (dd b g * gi) * dd a f +
        (k : Ω) ^ 2 * (2 * (d g * gi) - ∑ a, ∑ b, Θ a b * (dd a g * gi) * (dd b g * gi)) * f +
        k * (2 * ∑ a, u a * (dd a g * gi) - ∑ a, ∑ b, Θ a b * dd a (dd b g * gi)) * f) := by sorry
