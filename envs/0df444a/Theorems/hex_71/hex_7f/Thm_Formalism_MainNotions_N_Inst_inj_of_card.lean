-- Prove2me | Theorems.hex_71.hex_7f.Thm_Formalism_MainNotions_N_Inst_inj_of_card
-- name    : Formalism.MainNotions.N.Inst.inj_of_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:22:31.287457+00:00
-- url     : https://prove2.me/theorems/717f6d60-c836-46bf-9792-0aa24861c4fe
-- title:
--   Inst: inj of card
-- statement:
--   The Inst construction uses the inj of card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L709-L780
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SecondPropositionEveryLocalisation.lean#L709-L780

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

theorem Formalism.MainNotions.N.Inst.inj_of_card {A : Type} [CommRing A] [IsDomain A] {t : ℕ} {F : Type} [Fintype F]
    (Φ : F → (Fin t → A)) (hinj : Function.Injective Φ) (P : Polynomial A)
    (hP : ∀ x, ∏ c, (Polynomial.X - Polynomial.C (Φ x c)) = P)
    (hcard : t.factorial ≤ Fintype.card F) (x : F) : Function.Injective (Φ x) := by sorry
