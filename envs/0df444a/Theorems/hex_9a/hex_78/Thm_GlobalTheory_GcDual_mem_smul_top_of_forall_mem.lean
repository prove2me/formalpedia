-- Prove2me | Theorems.hex_9a.hex_78.Thm_GlobalTheory_GcDual_mem_smul_top_of_forall_mem
-- name    : GlobalTheory.GcDual.mem_smul_top_of_forall_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:59:42.492536+00:00
-- url     : https://prove2.me/theorems/9a786a07-d148-59e2-93bf-0c622096e874
-- title:
--   Gc Dual: mem smul top of forall mem
-- statement:
--   The Gc Dual construction uses the mem smul top of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualOneFormsInvariantFieldsAffineOpen.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDualOneFormsInvariantFieldsAffineOpen.lean#L52-L59

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_60.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLieBasisCoeffsOfDerivationAffineOpen
import Definitions.hex_6f.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantFieldCoefficientsOfLinearVectorFi
import Definitions.hex_dd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieBasisDualPointsOfTangentModuleBasis
import Definitions.hex_43.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualOneFormsInvariantFieldsAffineOpen
import Theorems.hex_aa.hex_7a.Thm_GlobalTheory_FibreAcyclic_mem_smul_top_of_forall_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.TangentOrigin
noncomputable section
open GlobalTheory GlobalTheory.GcDual
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.GcDual.mem_smul_top_of_forall_mem (I : Ideal A) (x : Fin n → A) (hx : ∀ b, x b ∈ I) :
    x ∈ I • (⊤ : Submodule A (Fin n → A)) := by sorry
