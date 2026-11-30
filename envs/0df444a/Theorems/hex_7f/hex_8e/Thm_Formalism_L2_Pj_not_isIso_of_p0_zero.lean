-- Prove2me | Theorems.hex_7f.hex_8e.Thm_Formalism_L2_Pj_not_isIso_of_p0_zero
-- name    : Formalism.L2.Pj.not_isIso_of_p0_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:39:14.067885+00:00
-- url     : https://prove2.me/theorems/7f8e1da4-d55b-5ec9-b5bb-3e1bfe67ee7d
-- title:
--   Pj: not is Iso of p0 zero
-- statement:
--   The Pj construction uses the not is Iso of p0 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/OneCusp.lean#L14-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/OneCusp.lean#L14-L66

import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_e1.hex_f3.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneCusp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.not_isIso_of_p0_zero (X : Data E r) (h0 : X.p0 = 0) (ξ : Fin r → E) : ¬ X.IsIso ξ := by sorry
