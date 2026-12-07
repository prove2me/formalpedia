-- Prove2me | Theorems.hex_56.hex_e2.Thm_GlobalTheory_T_cutCocycles_locallyConstant_killed_by_uniformiserPow
-- name    : GlobalTheory.T.cutCocycles_locallyConstant_killed_by_uniformiserPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:49:54.636063+00:00
-- url     : https://prove2.me/theorems/56e2f846-ca21-518d-8f16-447d421d80f2
-- title:
--   T: cut Cocycles locally Constant killed by uniformiser Pow
-- statement:
--   The T construction uses the cut Cocycles locally Constant killed by uniformiser Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCocyclesLocallyConstantKilledByUniformiserPow.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CutCocyclesLocallyConstantKilledByUniformiserPow.lean#L12-L28

import Mathlib
import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_18.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOneMem
import Definitions.hex_1a.hex_6b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_HasPresCutCocycleLocalCoefficient
import Definitions.hex_90.hex_dd.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ExistsCocycleTorsionOfHasPres
import Definitions.hex_91.hex_d3.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_ContinuousLocalCoefficientRepTwist
import Definitions.hex_70.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodORingOfIntegers
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CutCocyclesLocallyConstantKilledByUniformiserPow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module TensorProduct GlobalTheory.UseLoc.Cases

theorem GlobalTheory.T.cutCocycles_locallyConstant_killed_by_uniformiserPow : ∀ (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw)
    (lam : ↥(OL C.LL)), Irreducible lam → GoodR D.nd i r → TruncatedSeriesCountingIdentities.FamilyContinuous i r →
    ∀ {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)), ∀ z ∈ cutCoc i w hw r Set.univ M,
    ∃ a : ℕ, (fun g => liftQ C.le k (z g)) ∈ divisibleCocycles (latC C (locOC C M)) ∧ ∀ g, lam ^ a • liftQ C.le k (z g) = 0 := by sorry
