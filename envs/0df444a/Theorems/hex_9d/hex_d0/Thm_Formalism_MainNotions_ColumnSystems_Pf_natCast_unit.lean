-- Prove2me | Theorems.hex_9d.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_natCast_unit
-- name    : Formalism.MainNotions.ColumnSystems.Pf.natCast_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:40.143942+00:00
-- url     : https://prove2.me/theorems/9dd08b7b-f6de-47ff-9c34-95e1531a349e
-- title:
--   Pf: nat Cast unit
-- statement:
--   The Pf construction uses the nat Cast unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L28-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/Kummer.lean#L28-L42

import Definitions.hex_5d.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_RestBlockForm
import Definitions.hex_44.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Kummer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.natCast_unit {O : Type*} [CommRing O] [IsLocalRing O] {p : ℕ} (hpO : ¬ IsUnit (p : O)) {n : ℕ}
    (hn : Nat.Coprime n p) : IsUnit (n : O) := by sorry
