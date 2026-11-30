-- Prove2me | Theorems.hex_d4.hex_0b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_hom_twistSub_monomial
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_twistSub_monomial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:48:04.77052+00:00
-- url     : https://prove2.me/theorems/d40bf784-7375-412f-bf7f-1e34f810e92c
-- title:
--   Standard Monomial Space: hom twist Sub monomial
-- statement:
--   The Standard Monomial Space construction uses the hom twist Sub monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L572-L589
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L572-L589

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.hom_twistSub_monomial {R : Type} [CommRing R] {ι : Type} {n : ℕ} (LL : Letters ι) (S : Set ι) (j : Fin n)
    (m : ι × Fin n →₀ ℕ) (a : R) :
    ∃ d : ι → ℕ, (monomial m a : MvPolynomial (ι × Fin n) R) ∈ Pol R n d ∧
      twistSub LL S j (monomial m a) ∈ Pol (GLLaurent R n) n d := by sorry
