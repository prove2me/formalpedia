-- Prove2me | Theorems.hex_d6.hex_99.Thm_GlobalTheory_ValRing_coe_repr_sum
-- name    : GlobalTheory.ValRing.coe_repr_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:27.664754+00:00
-- url     : https://prove2.me/theorems/d699a958-7b30-5ef1-9d61-97973c44586a
-- title:
--   Val Ring: coe repr sum
-- statement:
--   The Val Ring construction uses the coe repr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationRingModel.lean#L118-L123

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K) {Γ : Type} [Group Γ] {n : ℕ}

theorem GlobalTheory.ValRing.coe_repr_sum (ρ : Γ →* GL (Fin n) K) (S : Finset Γ) (b : Module.Basis (Fin n) O (lat O ρ S))
    (x : lat O ρ S) (l : Fin n) :
    ∑ i, algebraMap O K (b.repr x i) * ((b i : lat O ρ S) : Fin n → K) l = (x : Fin n → K) l := by sorry
