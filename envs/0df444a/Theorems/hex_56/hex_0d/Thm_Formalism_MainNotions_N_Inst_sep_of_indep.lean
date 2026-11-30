-- Prove2me | Theorems.hex_56.hex_0d.Thm_Formalism_MainNotions_N_Inst_sep_of_indep
-- name    : Formalism.MainNotions.N.Inst.sep_of_indep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:24:54.508055+00:00
-- url     : https://prove2.me/theorems/560d7a11-b826-5c8e-8450-734af8daa243
-- title:
--   Inst: sep of indep
-- statement:
--   The Inst construction uses the sep of indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L782-L799
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L782-L799

import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
import Definitions.hex_7f.hex_1c.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_BridgeDet
import Definitions.hex_82.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Inst
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Formalism.MainNotions.N
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem Formalism.MainNotions.N.Inst.sep_of_indep {A : Type} [CommRing A] [IsDomain A] {F : Type} [Fintype F] {q : ℕ}
    (hq : Fintype.card F = q) (b : Fin q → F → A)
    (hind : ∀ a : Fin q → A, (∀ x, ∑ k, a k * b k x = 0) → a = 0) (x y : F)
    (hxy : ∀ k, b k x = b k y) : x = y := by sorry
