-- Prove2me | Theorems.hex_a6.hex_8e.Thm_P2M_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_iso__32b6335c128a
-- name    : P2M_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_iso__32b6335c128a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:47:19.963155+00:00
-- url     : https://prove2.me/theorems/a68e1d40-7e49-51e2-b374-e39d11078bf6
-- title:
--   P2 M Formalism L2 SG Pf Id Blocks2 Conj h J iso  32b6335c128a: P2 M Formalism L2 SG Pf Id Blocks2 Conj h J iso  32b6335c128a
-- statement:
--   The P2 M Formalism L2 SG Pf Id Blocks2 Conj h J iso  32b6335c128a construction uses the P2 M Formalism L2 SG Pf Id Blocks2 Conj h J iso  32b6335c128a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L333-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L333-L336

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (v : InfinitePlace X.B.I.F)

theorem P2M_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_iso__32b6335c128a {n : ℕ} (ε : Fin n → Bool) {g : Matrix (Fin n) (Fin n) ℂ}
    (hg : gᴴ * Formalism.REAL.Jm ε * g = Formalism.REAL.Jm ε) (x y : Fin n → ℂ) : hJ ε (g *ᵥ x) (g *ᵥ y) = hJ ε x y := by sorry

alias «Formalism».«L2».«SG».«Pf».«IdBlocks2».«Conj».«hJ_iso'» := P2M_Formalism_L2_SG_Pf_IdBlocks2_Conj_hJ_iso__32b6335c128a
