-- Prove2me | Theorems.hex_a6.hex_d7.Thm_Formalism_L2_Pj_LPb_map_JK
-- name    : Formalism.L2.Pj.LPb.map_JK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T09:34:39.158984+00:00
-- url     : https://prove2.me/theorems/a6d757c0-ce74-4691-a577-304ed00104e0
-- title:
--   LPb: map JK
-- statement:
--   The LPb construction uses the map JK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L68-L70

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.map_JK (p : ℕ) (e : ℤ) : (JK D p e).map (algebraMap (𝓞 D.host.K) (𝓞 D.host.E)) = QE D p e := by sorry
