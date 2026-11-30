-- Prove2me | Theorems.hex_b0.hex_33.Thm_Formalism_L2_SG_Pf_FinXP_pinv_step
-- name    : Formalism.L2.SG.Pf.FinXP.pinv_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:11.720659+00:00
-- url     : https://prove2.me/theorems/b033b755-e300-5f15-8969-28fcbf0e2b54
-- title:
--   Fin XP: pinv step
-- statement:
--   The Fin XP construction uses the pinv step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L153-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L153-L158

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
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
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {K : Type} [Field K]

theorem Formalism.L2.SG.Pf.FinXP.pinv_step {N : ℕ} (p : Point K N) (y : Fin N) (h : y.val + 1 < N) :
    ((Formalism.L2.SG.PtCell.pinv p ⟨y.val + 1, h⟩).val + 1 = (Formalism.L2.SG.PtCell.pinv p y).val ∧
      Formalism.L2.SG.PtCell.pval p.1 (y.val + 1) = Formalism.L2.SG.PtCell.pval p.1 y.val) ∨
      (Formalism.L2.SG.PtCell.pinv p y).val < (Formalism.L2.SG.PtCell.pinv p ⟨y.val + 1, h⟩).val := by sorry
