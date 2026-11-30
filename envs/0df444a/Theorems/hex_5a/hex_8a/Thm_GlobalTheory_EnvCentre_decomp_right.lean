-- Prove2me | Theorems.hex_5a.hex_8a.Thm_GlobalTheory_EnvCentre_decomp_right
-- name    : GlobalTheory.EnvCentre.decomp_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:39:15.411533+00:00
-- url     : https://prove2.me/theorems/5a8aa1d2-5d39-5ad5-94fd-25e0d5659b62
-- title:
--   Env Centre: decomp right
-- statement:
--   The Env Centre construction uses the decomp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CenterEnvelopingAlgebraDirectSum.lean#L121-L123

import Mathlib
import Definitions.hex_b5.hex_5d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__AutomorphicFormsFiniteIdeal_b0faf62f09419ac0
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterTensorProductMemRange
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CenterEnvelopingAlgebraDirectSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutFinLit GlobalTheory.Published.AutFin
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (LieAt LieInf atPlace IsExpFam IsSmoothInf wordDer)
open scoped TensorProduct DirectSum Classical
open GlobalTheory GlobalTheory.EnvCentre
open UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {M L₁ L₂ : Type} [LieRing M] [LieAlgebra ℂ M] [LieRing L₁] [LieAlgebra ℂ L₁]
  [LieRing L₂] [LieAlgebra ℂ L₂]

theorem GlobalTheory.EnvCentre.decomp_right (j₁ : L₁ →ₗ⁅ℂ⁆ M) (j₂ : L₂ →ₗ⁅ℂ⁆ M) (p₁ p₂ hc h11 h21 h12 h22 hs) (b) :
    decomp j₁ j₂ p₁ p₂ hc h11 h21 h12 h22 hs (1 ⊗ₜ b) = lift ℂ ((ι ℂ).comp j₂) b := by sorry
