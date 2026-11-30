-- Prove2me | Theorems.hex_72.hex_6b.Thm_Formalism_MainNotions_EmbeddingTypes_multW_of_shape
-- name    : Formalism.MainNotions.EmbeddingTypes.multW_of_shape
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:07:25.105712+00:00
-- url     : https://prove2.me/theorems/726bc27c-15aa-5556-b65d-b083aafea721
-- title:
--   Embedding Types: mult W of shape
-- statement:
--   The Embedding Types construction uses the mult W of shape property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L824-L877
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L824-L877

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Classical
open Formalism.MainNotions.TruncatedSeriesCountingIdentities (Decl CoefExt locC)

theorem Formalism.MainNotions.EmbeddingTypes.multW_of_shape (k m t : ℕ) (sgn : ℤ) (Cl Lo : Finset ℤ) (μ μW : ℤ → ℤ) (μc : ℕ → ℤ → ℤ)
    (hS : ShapeJumps k m t sgn Cl Lo μ)
    (hadd : ∀ a, μ a = μW a + ∑ c ∈ Finset.Icc 1 t, μc c a)
    (hc : ∀ c ∈ Finset.Icc 1 t, ∀ a, μc c a = if a = (c : ℤ) - 1 then 1 else 0) (a : ℤ) :
    μW a = if a ∈ Cl ∪ Lo then 1 else 0 := by sorry
