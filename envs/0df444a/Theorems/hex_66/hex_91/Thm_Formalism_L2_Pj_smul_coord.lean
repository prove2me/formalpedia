-- Prove2me | Theorems.hex_66.hex_91.Thm_Formalism_L2_Pj_smul_coord
-- name    : Formalism.L2.Pj.smul_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:00:13.546766+00:00
-- url     : https://prove2.me/theorems/6691a95e-f720-5309-9da2-5a030eb2e3c3
-- title:
--   Pj: smul coord
-- statement:
--   The Pj construction uses the smul coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifGam.lean#L26-L27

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

theorem Formalism.L2.Pj.smul_coord (x : 𝓞 E) (w : Fin r → E) (a : Fin r) : (x • w) a = (x : E) * w a := by sorry
