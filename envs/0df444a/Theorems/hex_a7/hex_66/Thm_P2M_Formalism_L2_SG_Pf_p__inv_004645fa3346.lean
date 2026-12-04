-- Prove2me | Theorems.hex_a7.hex_66.Thm_P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346
-- name    : P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:55:15.746196+00:00
-- url     : https://prove2.me/theorems/a766e707-5dc9-5feb-b9f8-6ece7a039ff4
-- title:
--   P2 M Formalism L2 SG Pf p  inv 004645fa3346: P2 M Formalism L2 SG Pf p  inv 004645fa3346
-- statement:
--   The P2 M Formalism L2 SG Pf p  inv 004645fa3346 construction uses the P2 M Formalism L2 SG Pf p  inv 004645fa3346 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L148-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L148-L157

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type*} [Field K]

theorem P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346 : ∀ (bs : List (K × ℕ)) (i : ℕ), i < (bs.map Prod.snd).sum → pσ bs (pσ bs i) = i
  := by sorry

alias «Formalism».«L2».«SG».«Pf».«pσ_inv» := P2M_Formalism_L2_SG_Pf_p__inv_004645fa3346
