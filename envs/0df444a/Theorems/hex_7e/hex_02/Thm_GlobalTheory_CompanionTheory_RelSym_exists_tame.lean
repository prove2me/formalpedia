-- Prove2me | Theorems.hex_7e.hex_02.Thm_GlobalTheory_CompanionTheory_RelSym_exists_tame
-- name    : GlobalTheory.CompanionTheory.RelSym.exists_tame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:03:31.429315+00:00
-- url     : https://prove2.me/theorems/7e024a99-4e61-541f-824c-afec8795e59f
-- title:
--   Rel Sym: exists tame
-- statement:
--   The Rel Sym construction uses the exists tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L439-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelationSymmetry.lean#L439-L478

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open scoped commutatorElement
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.CompanionTheory.RelSym.exists_tame (hh : IsPlaceOver A w) (U : Subgroup ↥(Weil h)) (N : Subgroup (G E Ω)) [N.Normal]
    (hNo : IsOpen (N : Set (G E Ω)))
    (hNU : ∀ s : ↥(Ine (F := E) A), s.1 ∈ N → ineIncl h s ∈ U) :
    ∃ t : ↥U, ∀ i : ↥U, emb U i ∈ Ine (F := E) A → ∃ (n : ℤ) (a b : ↥U),
      emb U a ∈ Wild E A ∧ emb U b ∈ N ∧ emb U b ∈ Ine (F := E) A ∧ i = a * b * t ^ n := by sorry
