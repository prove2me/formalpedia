-- Prove2me | Theorems.hex_4f.hex_5f.Thm_Formalism_L2_G_Cmp_ratFn_iff
-- name    : Formalism.L2.G.Cmp.ratFn_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T07:59:41.671052+00:00
-- url     : https://prove2.me/theorems/4f5f5f20-445e-5137-bbf8-8de381b0505b
-- title:
--   Cmp: rat Fn iff
-- statement:
--   The Cmp construction uses the rat Fn iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L152-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/YvRatOfValRat.lean#L152-L152

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {p : ℕ} (G : GAtP p) {LL : Type} [Field LL] (e : LL →+* G.Kf)

theorem Formalism.L2.G.Cmp.ratFn_iff (F : G.Fn) : RatFn G e F ↔ IsRat e (evG G) F := by sorry
