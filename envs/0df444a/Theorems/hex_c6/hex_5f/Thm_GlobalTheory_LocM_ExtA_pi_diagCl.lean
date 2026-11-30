-- Prove2me | Theorems.hex_c6.hex_5f.Thm_GlobalTheory_LocM_ExtA_pi_diagCl
-- name    : GlobalTheory.LocM.ExtA.pi_diagCl
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:32:24.038132+00:00
-- url     : https://prove2.me/theorems/c65fd528-bced-5d2b-95ff-a3e34fd1847f
-- title:
--   Ext A: pi diag Cl
-- statement:
--   The Ext A construction uses the pi diag Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L539-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L539-L540

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))

theorem GlobalTheory.LocM.ExtA.pi_diagCl (Z₁ Z₂ : (Loc.pi L).Mdl) (c : (ExtA.pi G).Corr Z₁ Z₂) (v : ι) :
    (ExtA.pi G).diagCl Z₁ Z₂ c v = (G v).diagCl (Z₁ v) (Z₂ v) (c v) := by sorry

attribute [defeq] GlobalTheory.LocM.ExtA.pi_diagCl
