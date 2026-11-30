-- Prove2me | Theorems.hex_a4.hex_96.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jointType_le_biPol
-- name    : Formalism.MainNotions.G.Joints.StandardMonomialSpace.jointType_le_biPol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:42:55.936792+00:00
-- url     : https://prove2.me/theorems/a49612ba-d520-54fe-b328-9467f0d62466
-- title:
--   Standard Monomial Space: joint Type le bi Pol
-- statement:
--   The Standard Monomial Space construction uses the joint Type le bi Pol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2227-L2236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ValuationLowestDegreeMapFractionField.lean#L2227-L2236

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
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}

theorem Formalism.MainNotions.G.Joints.StandardMonomialSpace.jointType_le_biPol (Fd : Type) [Field Fd] [CharZero Fd] {N r K : ℕ} (LL : Letters (Fin N))
    (b' b'' : Fin N → ℕ) (P1 : PPath r N LL b') (P2 : PPath K N LL b'') :
    jointType Fd LL P1.mu P2.mu ≤ biPol Fd b' b'' := by sorry
