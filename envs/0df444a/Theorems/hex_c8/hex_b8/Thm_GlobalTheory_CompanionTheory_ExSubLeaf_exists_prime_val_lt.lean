-- Prove2me | Theorems.hex_c8.hex_b8.Thm_GlobalTheory_CompanionTheory_ExSubLeaf_exists_prime_val_lt
-- name    : GlobalTheory.CompanionTheory.ExSubLeaf.exists_prime_val_lt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:24:11.041619+00:00
-- url     : https://prove2.me/theorems/c8b84835-b293-5e88-a831-61a12a8f1d36
-- title:
--   Ex Sub Leaf: exists prime val lt
-- statement:
--   The Ex Sub Leaf construction uses the exists prime val lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L13-L26

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExSubLeaf

theorem GlobalTheory.CompanionTheory.ExSubLeaf.exists_prime_val_lt {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w) :
    ∃ p : ℕ, p.Prime ∧ A.valuation ((p : ℕ) : Ω) < 1 := by sorry
