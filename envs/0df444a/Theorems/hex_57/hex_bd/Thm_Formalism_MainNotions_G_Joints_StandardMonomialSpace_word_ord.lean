-- Prove2me | Theorems.hex_57.hex_bd.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_word_ord
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.word_ord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:34:06.380139+00:00
-- url     : https://prove2.me/theorems/57bd5d1c-2286-5f60-8574-e8bd24c89bee
-- title:
--   Standard Monomial Space: word ord
-- statement:
--   The Standard Monomial Space construction uses the word ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1033-L1090
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L1033-L1090

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
variable {n' r : ℕ} [NeZero n'] (F : Frames n' r) (j : ℤ)

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.word_ord {R : Type} [CommRing R] {K : ℕ} (b' b'' : Fin (segN F j) → ℕ)
    (a : MvPolynomial (Fin (segN F j) × Fin r) R) (ha : a ∈ Pol R r b')
    (g : MvPolynomial (Fin (segN F j) × Fin K) R) (hg : g ∈ Pol R K b'') :
    ∀ mm ∈ (plEmb R r K (segRen F j R r a) * nmEmb R r K (segRen F j R K g)).support, ∀ i,
      ordDeg mm (segE F j i) = if Even (segE F j i) then b'' i else b' i := by sorry
