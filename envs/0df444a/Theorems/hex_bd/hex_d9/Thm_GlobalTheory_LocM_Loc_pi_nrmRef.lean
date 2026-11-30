-- Prove2me | Theorems.hex_bd.hex_d9.Thm_GlobalTheory_LocM_Loc_pi_nrmRef
-- name    : GlobalTheory.LocM.Loc.pi_nrmRef
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:58:00.267389+00:00
-- url     : https://prove2.me/theorems/bdd921d4-07e1-5417-ae29-5ba9ab904fa1
-- title:
--   Loc: pi nrm Ref
-- statement:
--   The Loc construction uses the pi nrm Ref property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L455-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExtensionPropertyPi.lean#L455-L457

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
variable (L : ι → ModuliIntegralCharts.Loc D r j p)

theorem GlobalTheory.LocM.Loc.pi_nrmRef (l : ModuliIntegralCharts.PsiT D → ℕ → ℤ) (f : (Loc.pi L).Sec ((Loc.pi L).Lb l)) (v : ι)
    (y : (L v).Pt (L v).YY) :
    (Loc.pi L).nrmRef l f ⟨v, y⟩ = (L v).nrmRef l (f v) y := by sorry

attribute [defeq] GlobalTheory.LocM.Loc.pi_nrmRef
