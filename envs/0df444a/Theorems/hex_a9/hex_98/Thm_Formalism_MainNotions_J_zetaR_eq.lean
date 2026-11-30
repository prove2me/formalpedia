-- Prove2me | Theorems.hex_a9.hex_98.Thm_Formalism_MainNotions_J_zetaR_eq
-- name    : Formalism.MainNotions.J.zetaR_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:18:25.46071+00:00
-- url     : https://prove2.me/theorems/a998c521-eaf0-430f-b096-eb05e7bbf2dc
-- title:
--   J: zeta R eq
-- statement:
--   The J construction uses the zeta R eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLb.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/SfromGLb.lean#L44-L55

import Mathlib
import Definitions.hex_62.hex_e9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLa
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_7d.hex_13.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open NumberField Formalism.HermitianLatticesTheory Formalism.BasicNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.J.zetaR_eq (M : ℕ) (hM : 2 ≤ M) : (riemannZeta (M : ℂ)).re = StandardLattice.zetaR M := by sorry
