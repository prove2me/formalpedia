-- Prove2me | Theorems.hex_af.hex_8c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_proj_word_biPol
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_word_biPol
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:59.907965+00:00
-- url     : https://prove2.me/theorems/af8cd321-24b1-58fc-93dc-76a3be431e00
-- title:
--   Standard Monomial Space: proj word bi Pol
-- statement:
--   The Standard Monomial Space construction uses the proj word bi Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2285-L2333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2285-L2333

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.proj_word_biPol {R : Type} [CommRing R] {N r K : ℕ} (b' b'' : Fin N → ℕ)
    (a : MvPolynomial (Fin N × Fin r) R) (ha : a ∈ Pol R r b')
    (g : MvPolynomial (Fin N × Fin K) R) (hg : g ∈ Pol R K b'') :
    rename (plVar (K := K)) a * rename (tanVar (r := r)) g ∈ biPol R b' b'' := by sorry
