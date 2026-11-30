-- Prove2me | Theorems.hex_69.hex_c9.Thm_Formalism_L2_Pj_eq_zero_of_trace_int
-- name    : Formalism.L2.Pj.eq_zero_of_trace_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:44.767919+00:00
-- url     : https://prove2.me/theorems/69c9133c-ca69-5954-b542-995b650091ec
-- title:
--   Pj: eq zero of trace int
-- statement:
--   The Pj construction uses the eq zero of trace int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L17-L24

import Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
import Definitions.hex_27.hex_b4.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGam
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

theorem Formalism.L2.Pj.eq_zero_of_trace_int {z : E} (h : ∀ c : 𝓞 E, Algebra.trace ℚ E ((c : E) * z) = 0) : z = 0 := by sorry
