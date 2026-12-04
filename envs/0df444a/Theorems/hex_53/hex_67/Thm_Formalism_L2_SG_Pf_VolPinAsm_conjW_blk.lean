-- Prove2me | Theorems.hex_53.hex_67.Thm_Formalism_L2_SG_Pf_VolPinAsm_conjW_blk
-- name    : Formalism.L2.SG.Pf.VolPinAsm.conjW_blk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:28:32.459923+00:00
-- url     : https://prove2.me/theorems/536751fa-8aa9-57f4-8b62-d0eb65844e8c
-- title:
--   Vol Pin Asm: conj W blk
-- statement:
--   The Vol Pin Asm construction uses the conj W blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L129-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/BlkOfOfPtEntry.lean#L129-L176

import Mathlib
import Definitions.hex_a5.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_VolumeDictionaryLuDecomposition
import Definitions.hex_c4.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IndexCocycleOrbits_PtEntryExists
import Definitions.hex_ed.hex_bf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AdmNPf
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_91.hex_6e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BlkOfOfPtEntry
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
open NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PairVal Formalism.L2.SG.Pf.StabilizerIndexVolumes
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.VolPinAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.SG.Pf.VolPinAsm.conjW_blk {w : Point D.host.E (D.R.rS + 1)} {β : GLR D} (hβ : β ∈ StSet (ptMat w))
    (c d : Fin (D.R.rS + 1)) (hcd : c < d)
    (hb : Formalism.L2.SG.RealObj.blkOf w.1 c.1 ≠ Formalism.L2.SG.RealObj.blkOf w.1 d.1) :
    ((ptMat w)⁻¹ * (β : MatR D) * ptMat w) c d = 0 := by sorry
