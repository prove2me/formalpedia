-- Prove2me | Theorems.hex_78.hex_7b.Thm_Formalism_L2_SG_Pf_FinXP_pperm_step
-- name    : Formalism.L2.SG.Pf.FinXP.pperm_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:33:09.255921+00:00
-- url     : https://prove2.me/theorems/787ba34c-69ce-5ad1-88a9-e04f661f52c1
-- title:
--   Fin XP: pperm step
-- statement:
--   The Fin XP construction uses the pperm step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L128-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AtPtRel.lean#L128-L151

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_5f.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellInv
import Definitions.hex_55.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellGeo
import Definitions.hex_34.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellFin
import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_22.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AtPtRel
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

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

theorem Formalism.L2.SG.Pf.FinXP.pperm_step (bs : List (K × ℕ)) (hpos : ∀ b ∈ bs, 1 ≤ b.2) (i : ℕ) (hi : i + 1 < (bs.map Prod.snd).sum) :
    (Formalism.L2.SG.PtCell.pperm bs (i + 1) + 1 = Formalism.L2.SG.PtCell.pperm bs i ∧
      Formalism.L2.SG.PtCell.pval bs (i + 1) = Formalism.L2.SG.PtCell.pval bs i) ∨
      Formalism.L2.SG.PtCell.pperm bs i < Formalism.L2.SG.PtCell.pperm bs (i + 1) := by sorry
