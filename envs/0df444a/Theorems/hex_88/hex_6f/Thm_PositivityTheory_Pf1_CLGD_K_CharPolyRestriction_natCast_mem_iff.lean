-- Prove2me | Theorems.hex_88.hex_6f.Thm_PositivityTheory_Pf1_CLGD_K_CharPolyRestriction_natCast_mem_iff
-- name    : PositivityTheory.Pf1.CLGD.K.CharPolyRestriction.natCast_mem_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:36:53.284193+00:00
-- url     : https://prove2.me/theorems/886f85f4-8ed9-5588-8a8c-590d66aea808
-- title:
--   Char Poly Restriction: nat Cast mem iff
-- statement:
--   The Char Poly Restriction construction uses the nat Cast mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CharPolyRestriction.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/WeilGroupRestriction/CharPolyRestriction.lean#L20-L24

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_61.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FontaineParameterInvariantUnderConjugation
import Definitions.hex_c9.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PstAndWdAtOfIsRegAlg_127de3d2cd85db43
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_cc.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CharPolyRestriction
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d7.hex_d1.Thm_PI_UnitaryGroupMassFormula_UnipVal_Main_natCast_mem_iff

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
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst GlobalTheory.UnitaryBC GlobalTheory.HeckeGal Neutral.B1 Formalism.L2.Host Formalism.MainNotions.N
open PositivityTheory.Pf1.CLGD.DescRes
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K
open PositivityTheory.Pf1.CLGD.K.CharPolyRestriction

theorem PositivityTheory.Pf1.CLGD.K.CharPolyRestriction.natCast_mem_iff {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] {A : ValuationSubring Ω}
    {v : HeightOneSpectrum (𝓞 K)} (h : IsPlaceOver A v) (n : ℕ) :
    ((n : ℕ) : 𝓞 K) ∈ v.asIdeal ↔ A.valuation ((n : ℕ) : Ω) < 1 := by sorry
