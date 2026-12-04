-- Prove2me | Theorems.hex_74.hex_76.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_sub_mem_of
-- name    : Formalism.L2.SG.Pf.IdBlocks2.Conj.sub_mem_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:47:46.251931+00:00
-- url     : https://prove2.me/theorems/7476da8a-7f3a-554c-83fb-e2a7b232edfe
-- title:
--   Conj: sub mem of
-- statement:
--   The Conj construction uses the sub mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L38-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/IdCellOffCHoldsOfVol.lean#L38-L52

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Conj
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.Pf.IdBlocks2.Conj.sub_mem_of (e : Fin r → Fin n → ℂ) (m : Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ b : Fin r, m *ᵥ e b - e b ∈ spanLt e b.1) (a : ℕ) :
    ∀ w ∈ spanLt e (a + 1), m *ᵥ w - w ∈ spanLt e a := by sorry
