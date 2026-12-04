-- Prove2me | Theorems.hex_a9.hex_ce.Thm_Formalism_L2_SG_Pf_ptEntry_eq_pv
-- name    : Formalism.L2.SG.Pf.ptEntry_eq_pv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:05:53.064004+00:00
-- url     : https://prove2.me/theorems/a9ce4392-9669-5b86-a44e-1bfed88ec337
-- title:
--   Pf: pt Entry eq pv
-- statement:
--   The Pf construction uses the pt Entry eq pv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L112-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PairValPf.lean#L112-L137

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

theorem Formalism.L2.SG.Pf.ptEntry_eq_pv : ∀ (bs : List (K × ℕ)) (i j : ℕ), i < (bs.map Prod.snd).sum →
    ptEntry bs i j = if j = pσ bs i then pv bs i else 0
  := by sorry
