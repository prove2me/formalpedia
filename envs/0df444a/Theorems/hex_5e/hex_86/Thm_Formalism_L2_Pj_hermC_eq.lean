-- Prove2me | Theorems.hex_5e.hex_86.Thm_Formalism_L2_Pj_hermC_eq
-- name    : Formalism.L2.Pj.hermC_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:50:28.59163+00:00
-- url     : https://prove2.me/theorems/5e86bb93-3633-5822-bf5f-32912d92f107
-- title:
--   Pj: herm C eq
-- statement:
--   The Pj construction uses the herm C eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PerFrLact.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PerFrLact.lean#L17-L19

import Definitions.hex_41.hex_25.Def_Formalism_LocalToGlobal_ProjectiveLattices_FibreUniformisationLevelTwo
import Definitions.hex_84.hex_5c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PerFrLact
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem Formalism.L2.Pj.hermC_eq (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E) (u w : Fin r → ℂ) :
    hermC τ G u w = u ⬝ᵥ ((G.map τ) *ᵥ star w) := by sorry
