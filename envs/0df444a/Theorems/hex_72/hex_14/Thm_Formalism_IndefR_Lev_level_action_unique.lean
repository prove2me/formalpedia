-- Prove2me | Theorems.hex_72.hex_14.Thm_Formalism_IndefR_Lev_level_action_unique
-- name    : Formalism.IndefR.Lev.level_action_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:37.622888+00:00
-- url     : https://prove2.me/theorems/72144b7c-95c1-5a36-b985-436ac76db6f4
-- title:
--   Lev: level action unique
-- statement:
--   The Lev construction uses the level action unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SubgroupCharExtensionOneApply.lean#L280-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SubgroupCharExtensionOneApply.lean#L280-L284

import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Lev
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V : HSp D} {β : GL (Fin V.rank) (EAf D)} {L : Formalism.L2.DIV.LevDat D.host.E ℂ V.rank}

theorem Formalism.IndefR.Lev.level_action_unique {g0 : Formalism.L2.DIV.G0 L.Pg L.r} {F F₁ F₂ : GA D V → ℂ} (hex : ∃ κ, IsLevelLift V β L g0 κ)
    (h₁ : IsLevelActionImage V β L g0 F F₁) (h₂ : IsLevelActionImage V β L g0 F F₂) : F₁ = F₂ := by sorry
