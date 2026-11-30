-- Prove2me | Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_flattened_weight_dominant
-- name    : Formalism.MainNotions.flipOneThree.Pf.flattened_weight_dominant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:33:37.68112+00:00
-- url     : https://prove2.me/theorems/78e3b77c-4a96-525d-8902-7b30018c53a5
-- title:
--   Pf: flattened weight dominant
-- statement:
--   The Pf construction uses the flattened weight dominant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L25-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean#L25-L46

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
import Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.flattened_weight_dominant {n' : ℕ} (m : ℕ) {TT : Finset (Fin n')} (al be : TT → ℕ) : IsDominant (flatW m al be) := by sorry
