-- Prove2me | Theorems.hex_6b.hex_f1.Thm_GlobalTheory_CompanionTheory_LocHecke_levOp_conv
-- name    : GlobalTheory.CompanionTheory.LocHecke.levOp_conv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:02:52.458208+00:00
-- url     : https://prove2.me/theorems/6bf197cf-da95-5f7d-834a-667b2232b81b
-- title:
--   Loc Hecke: lev Op conv
-- statement:
--   The Loc Hecke construction uses the lev Op conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L204-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalAlgebraHolds.lean#L204-L296

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_d5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTraceIndicatorLevelLocalUnitary
import Definitions.hex_11.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalAlgebraHolds
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.TwTrLin PositivityTheory.Rg.BcB.F.Eig
open scoped Classical Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocHecke
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LocHecke.levOp_conv (ρ : Representation ℂ G V) {K K' : Subgroup G} (ho : IsOpen (K' : Set G)) (hle : K' ≤ K)
    (hidx : K'.relIndex K ≠ 0) {f₁ f₂ : G → ℂ} (h₁ : IsHecke K' f₁) (h₂ : IsHecke K' f₂) {v : V}
    (hv : v ∈ fixed ρ K') :
    levOp ρ K K' (fun y => hint K fun z => f₁ z * f₂ (z⁻¹ * y)) LinearMap.id v =
      levOp ρ K K' f₁ LinearMap.id (levOp ρ K K' f₂ LinearMap.id v) := by sorry
