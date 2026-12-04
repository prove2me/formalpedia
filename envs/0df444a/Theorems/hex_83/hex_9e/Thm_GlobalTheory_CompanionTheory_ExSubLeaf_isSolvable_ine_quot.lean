-- Prove2me | Theorems.hex_83.hex_9e.Thm_GlobalTheory_CompanionTheory_ExSubLeaf_isSolvable_ine_quot
-- name    : GlobalTheory.CompanionTheory.ExSubLeaf.isSolvable_ine_quot
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:56.650816+00:00
-- url     : https://prove2.me/theorems/839e2add-a587-56d0-a96d-692d8784ab86
-- title:
--   Ex Sub Leaf: is Solvable ine quot
-- statement:
--   The Ex Sub Leaf construction uses the is Solvable ine quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L58-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L58-L137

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

theorem GlobalTheory.CompanionTheory.ExSubLeaf.isSolvable_ine_quot {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} (h : IsPlaceOver A w)
    (K : Subgroup ↥(Ine (F := E) A)) [K.Normal] (hK : IsOpen (K : Set ↥(Ine (F := E) A))) :
    Group.IsSolvable (↥(Ine (F := E) A) ⧸ K) := by sorry
