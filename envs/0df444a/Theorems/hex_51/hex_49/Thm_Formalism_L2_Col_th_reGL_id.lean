-- Prove2me | Theorems.hex_51.hex_49.Thm_Formalism_L2_Col_th_reGL_id
-- name    : Formalism.L2.Col.th_reGL_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:32:22.590177+00:00
-- url     : https://prove2.me/theorems/5149fc3a-9f10-5644-bf94-5b82fc191add
-- title:
--   Col: th re GL id
-- statement:
--   The Col construction uses the th re GL id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CharactersLevelZeroAgree.lean#L14-L16

import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_0f.hex_43.Def_Formalism_LocalToGlobal_Columns_CharactersLevelZeroAgree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Col.th_reGL_id {n : ℕ} (R : Type) [CommRing R] :
    (Formalism.L2.Forms.reGL (rfl : n = n) R).toMonoidHom = MonoidHom.id (GL (Fin n) R) := by sorry
