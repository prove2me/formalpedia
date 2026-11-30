-- Prove2me | Theorems.hex_d0.hex_c7.Thm_Formalism_MainNotions_MinorIntegralityTorus_e_mem_lam
-- name    : Formalism.MainNotions.MinorIntegralityTorus.e_mem_lam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:39:35.083719+00:00
-- url     : https://prove2.me/theorems/d0c79408-7ac9-5235-906c-25c32a09e9ca
-- title:
--   Minor Integrality Torus: e mem lam
-- statement:
--   The Minor Integrality Torus construction uses the e mem lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L122-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/MinorIntegralityTorus.lean#L122-L127

import Definitions.hex_07.hex_3e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KTwoMinorIntegrality
import Definitions.hex_45.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MinorIntegralityTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.MinorIntegralityTorus
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem Formalism.MainNotions.MinorIntegralityTorus.e_mem_lam {T : D.host.E} (Λ : Submodule (𝓞 D.host.E) (hS D).V) (F : LFlag (hS D) D.R.rS T)
    (hX : XLam Λ F = XS D F.fl) (a : Fin D.R.rS) : F.fl.e a ∈ Λ := by sorry
