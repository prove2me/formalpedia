-- Prove2me | Theorems.hex_8f.hex_8c.Thm_GlobalTheory_LPositivity_norm_le_of_hasParam
-- name    : GlobalTheory.LPositivity.norm_le_of_hasParam
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:38:51.60154+00:00
-- url     : https://prove2.me/theorems/8f8c31b5-d484-56e1-af3f-1f14838cbb4f
-- title:
--   LPositivity: norm le of has Param
-- statement:
--   The LPositivity construction uses the norm le of has Param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoOneOfSummable.lean#L215-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TendstoOneOfSummable.lean#L215-L242

import Mathlib
import Definitions.hex_e7.hex_d2.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UnitarySphericalReps
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_55.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SatakeTrivialRangeBound
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_bc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BcParamEqOfSatUEq
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_f4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedConjugatePlaceUniformiser
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryConjugateDualStatement
import Definitions.hex_71.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemilinearEquivPreservesPropertiesStatement
import Definitions.hex_4a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeActsByScalarCommutativeStatement
import Definitions.hex_8a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterOfSphericalStatement
import Definitions.hex_82.hex_66.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitaryStatement
import Definitions.hex_ed.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisaStatement
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGLStatement
import Definitions.hex_67.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeParameterGLStarEqInvOfUnitarisableStatement
import Definitions.hex_36.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverseStatement
import Definitions.hex_d0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqValueEqOneAtInertPlaceOfRestrictsToQuadraticStatement
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LPositivity
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.UnitarySphericalReps
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)}
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)} {h : w.under (𝓞 F) = v}
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GLoc σ J v) V} {B : Multiset ℂˣ}
  (hc : IsCMExt F E σ) (hJ : IsHermND σ J) (hL : Submodule.IsLattice E L) (hd : IsSelfDualAt σ J L v)
include hc hJ hL hd

theorem GlobalTheory.LPositivity.norm_le_of_hasParam (h1 : GlobalTheory.IndefiniteRowSideFullHecke.SatakeTrivialRangeBound.SatakeTrivialBound) (h2 : GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.SatakeBoundInert)
    (hi : ρ.IsIrreducible) (ha : IsSmooth ρ) (hu : GlobalTheory.LGrp.IsUnitarisable ρ) (hB : HasParam σ J L h ρ B) :
    ∀ b ∈ B, ‖(b : ℂ)‖ ≤ ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ^ (((n : ℝ) - 1) / 2) := by sorry
