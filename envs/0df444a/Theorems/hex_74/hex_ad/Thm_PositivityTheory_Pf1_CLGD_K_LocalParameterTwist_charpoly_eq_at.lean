-- Prove2me | Theorems.hex_74.hex_ad.Thm_PositivityTheory_Pf1_CLGD_K_LocalParameterTwist_charpoly_eq_at
-- name    : PositivityTheory.Pf1.CLGD.K.LocalParameterTwist.charpoly_eq_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:42:51.866065+00:00
-- url     : https://prove2.me/theorems/74adcd04-6041-5376-8336-182777262148
-- title:
--   Local Parameter Twist: charpoly eq at
-- statement:
--   The Local Parameter Twist construction uses the charpoly eq at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/LocalParameterTwist.lean#L164-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/LocalParameterTwist.lean#L164-L187

import Mathlib
import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNatCastNotMem
import Definitions.hex_c5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSatakeOfIsLocComp
import Definitions.hex_d4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleRestrictNormalFiniteIndex
import Definitions.hex_3a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleOfRestrictNormalFiniteIndex
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_b9.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_LocalParameterTwist
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal
  Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.LocalParameterTwist
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]

theorem PositivityTheory.Pf1.CLGD.K.LocalParameterTwist.charpoly_eq_at (hL : GlobalTheory.Published.LocalLanglandsGL) [IsCMField E] (X : CMExt E Ω) {a : ℕ} {π : CuspSub E a}
    {P : CuspSub X.M a} {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) {r : G E Ω →* GL (Fin a) (Qbar l)} {wt : ℤ}
    {HT : (E →+* Qbar l) → Multiset ℤ} {r' : G X.M Ω →* GL (Fin a) (Qbar l)} {wt' : ℤ}
    {HT' : (X.M →+* Qbar l) → Multiset ℤ} (H : IsGalRepOf π (quadChar E ^ a) ι r wt HT)
    (H' : IsGalRepOf P (quadChar X.M ^ a) ι r' wt' HT') {A : ValuationSubring Ω} {w' : HeightOneSpectrum (𝓞 X.M)}
    (h' : IsPlaceOver A w') (hl' : ((l : ℕ) : 𝓞 X.M) ∉ w'.asIdeal)
    (hW : ∀ f : ℕ, normV w' = normV (w'.under (𝓞 E)) ^ f →
      ∃ B, (CG.mk π).HasSat (w'.under (𝓞 E)) B ∧ (CG.mk P).HasSat w' (B.map (· ^ f)))
    (σ : Weil h') :
    ((r' σ : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly =
      ((r (resG E (σ : G X.M Ω)) : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l)).charpoly := by sorry
