-- Prove2me | Theorems.hex_56.hex_10.Thm_UpperTheory_V_Z_Sym_Ga_autIso
-- name    : UpperTheory.V.Z.Sym.Ga.autIso
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T13:52:05.754381+00:00
-- url     : https://prove2.me/theorems/56105707-d555-5a9a-9ebf-857417feaced
-- title:
--   Ga: aut Iso
-- statement:
--   The Ga construction uses the aut Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/WeightKernels/TwistRatios/AutIso.lean#L74-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/WeightKernels/TwistRatios/AutIso.lean#L74-L83

import Definitions.hex_5f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_WeightKernels_GoodSet
import Definitions.hex_08.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LevelIso
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
import Definitions.hex_44.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_WeightKernels_TwistRatios_AutIso
import Theorems.hex_e2.hex_0e.Thm_GlobalTheory_LocGL_IsSpeh_tw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.SplitWeil
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Dict
open UpperTheory.V.W (Plc Lp)
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Z.Sym.Ga.AutomorphyInvariantUnderRepIso

theorem UpperTheory.V.Z.Sym.Ga.autIso :
    ∀ (L Ω : Type) [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (n : ℕ) (r r' : G L Ω →* GL (Fin n) (Qbar l)), RepIso r r' → (IsAutC ι r → IsAutC ι r') ∧ (IsAutCsd ι r → IsAutCsd ι r') ∧ (IsIrr r → IsIrr r') ∧ (IrrOpen r → IrrOpen r') ∧ RepIso r' r ∧ ∀ ξ, RepIso (tw r ξ) (tw r' ξ) := by sorry
