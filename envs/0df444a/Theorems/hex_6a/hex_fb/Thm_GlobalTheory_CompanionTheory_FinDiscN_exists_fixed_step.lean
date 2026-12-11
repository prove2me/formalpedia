-- Prove2me | Theorems.hex_6a.hex_fb.Thm_GlobalTheory_CompanionTheory_FinDiscN_exists_fixed_step
-- name    : GlobalTheory.CompanionTheory.FinDiscN.exists_fixed_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-11T06:27:57.348678+00:00
-- url     : https://prove2.me/theorems/6afb2ad6-6dc8-528e-a484-89e8a2b11c74
-- title:
--   Fin Disc N: exists fixed step
-- statement:
--   The Fin Disc N construction uses the exists fixed step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiscreteSpectrum.lean#L75-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiscreteSpectrum.lean#L75-L106

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_a3.hex_05.Thm_Formalism_IndefR_Cx_CxCore_stable
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}

theorem GlobalTheory.CompanionTheory.FinDiscN.exists_fixed_step {V : Submodule ℂ (Sm E N)} (hV : IsDiscrete V) (W : Submodule ℂ (Kinf E N → ℂ))
    (w : HeightOneSpectrum (𝓞 E)) {K : Subgroup (GL (Fin N) (w.adicCompletion E))}
    (hK : IsCompact (K : Set (GL (Fin N) (w.adicCompletion E))))
    {x : V} (hx0 : x ≠ 0) (hx : x ∈ fixed (locRepD hV.stable w) K)
    (C : Set (GL (Fin N) (Af E))) (hC : ∀ c ∈ C, GeneralLinearGroup.map (pLoc E w) c = 1)
    {ψ : Sm E N} (hψ : ψ ∈ V) (h0 : ψ ≠ 0) (ht : TypeW W ψ) (hc : ∀ c ∈ C, finRep E N c ψ = ψ) :
    ∃ ψ' ∈ V, ψ' ≠ 0 ∧ TypeW W ψ' ∧ (∀ c ∈ C, finRep E N c ψ' = ψ') ∧
      ∀ k ∈ K, finRep E N (locGL E N w k) ψ' = ψ' := by sorry
