-- Prove2me | Theorems.hex_5c.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_is_theta_zero_iff
-- name    : Formalism.L2.GlobalTheoryTheory.is_theta_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:50:53.544005+00:00
-- url     : https://prove2.me/theorems/5cefd308-1042-55ae-996a-58d934f5a86c
-- title:
--   Global Theory Theory: is theta zero iff
-- statement:
--   The Global Theory Theory construction uses the is theta zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L20-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/NormSqLatticeFunctionEq.lean#L20-L30

import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions NumberField

theorem Formalism.L2.GlobalTheoryTheory.is_theta_zero_iff (d : ℕ) (Λ : AddSubgroup ℂ) (G : ℂ → ℂ) : GL3Theta.IsTheta0 d Λ G ↔ IsTheta0 d Λ G := by sorry
