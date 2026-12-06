-- Prove2me | Theorems.hex_bc.hex_61.Thm_GlobalTheory_CompanionTheory_LocalParam_charpoly_of_pos
-- name    : GlobalTheory.CompanionTheory.LocalParam.charpoly_of_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:12:27.798487+00:00
-- url     : https://prove2.me/theorems/bc61f520-8db8-5e5e-8a8e-89238ee05091
-- title:
--   Local Param: charpoly of pos
-- statement:
--   The Local Param construction uses the charpoly of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L273-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationsOfExistenceOfSubgroup.lean#L273-L289

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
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
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.CompanionTheory.LocalParam.charpoly_of_pos {n : ℕ} (a b : WDRep h (Fin n → ℂ)) {U : Subgroup ↥(Weil h)} (hU : LocalGlobalAboveLAlt.Sub U)
    (hpos : ∀ t ∈ U, deg t ≠ 0 → (a.ρ t).charpoly = (b.ρ t).charpoly)
    {g : ↥(Weil h)} (hg : g ∈ U) : (a.ρ g).charpoly = (b.ρ g).charpoly := by sorry
