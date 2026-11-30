-- Prove2me | Theorems.hex_86.hex_82.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_pol_vars_deg
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_vars_deg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:03.60666+00:00
-- url     : https://prove2.me/theorems/8682f372-9723-5c8e-8957-3c3ef08a5594
-- title:
--   Standard Monomial Space: pol vars deg
-- statement:
--   The Standard Monomial Space construction uses the pol vars deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L918-L926
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L918-L926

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

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.pol_vars_deg {R ι : Type} [CommRing R] {n : ℕ} {d : ι → ℕ} {g : MvPolynomial (ι × Fin n) R}
    (hg : g ∈ Pol R n d) {u : ι × Fin n} (hu : u ∈ g.vars) : d u.1 ≠ 0 := by sorry
