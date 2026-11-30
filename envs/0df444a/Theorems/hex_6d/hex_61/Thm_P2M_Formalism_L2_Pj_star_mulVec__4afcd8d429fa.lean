-- Prove2me | Theorems.hex_6d.hex_61.Thm_P2M_Formalism_L2_Pj_star_mulVec__4afcd8d429fa
-- name    : P2M_Formalism_L2_Pj_star_mulVec__4afcd8d429fa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:50.617488+00:00
-- url     : https://prove2.me/theorems/6d61a490-5104-5a46-90fe-03ead957d4ee
-- title:
--   P2 M Formalism L2 Pj star mul Vec  4afcd8d429fa: P2 M Formalism L2 Pj star mul Vec  4afcd8d429fa
-- statement:
--   The P2 M Formalism L2 Pj star mul Vec  4afcd8d429fa construction uses the P2 M Formalism L2 Pj star mul Vec  4afcd8d429fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PerFrLact.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/PerFrLact.lean#L21-L24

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

theorem P2M_Formalism_L2_Pj_star_mulVec__4afcd8d429fa (A : Matrix (Fin r) (Fin r) ℂ) (w : Fin r → ℂ) :
    star (A *ᵥ w) = (A.map (starRingEnd ℂ)) *ᵥ star w := by sorry

alias «Formalism».«L2».«Pj».«star_mulVec'» := P2M_Formalism_L2_Pj_star_mulVec__4afcd8d429fa
