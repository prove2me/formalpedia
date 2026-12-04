-- Prove2me | Theorems.hex_c6.hex_ac.Thm_Formalism_L2_Col_decorated_point_equivariant
-- name    : Formalism.L2.Col.decorated_point_equivariant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:57:10.249259+00:00
-- url     : https://prove2.me/theorems/c6ac2c87-c4db-5a28-a28e-4e892696c28e
-- title:
--   Col: decorated point equivariant
-- statement:
--   The Col construction uses the decorated point equivariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AdelicLemmas.lean#L1097-L1098
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/AdelicLemmas.lean#L1097-L1098

import Definitions.hex_f9.hex_1c.Def_Formalism_LocalToGlobal_Columns_Adelic
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn princAt resS intGL frGL)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E))

theorem Formalism.L2.Col.decorated_point_equivariant (H : Subgroup (GLG E n SG)) : DecoPtEqv hc n ST SG H := by sorry
