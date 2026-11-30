-- Prove2me | Theorems.hex_58.hex_78.Thm_GlobalTheory_WittRootsOfUnity_isClosed_F
-- name    : GlobalTheory.WittRootsOfUnity.isClosed_F
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:26:33.959294+00:00
-- url     : https://prove2.me/theorems/5878693c-b6fa-581f-acfa-28ee2207187f
-- title:
--   Witt Roots Of Unity: is Closed F
-- statement:
--   The Witt Roots Of Unity construction uses the is Closed F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L311-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L311-L339

import Definitions.hex_89.hex_10.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBeCob
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_b1.hex_41.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_FlowTwoTorsionWp
import Definitions.hex_ad.hex_db.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_ChordEquation
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemClosureRootsOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.WittRootsOfUnity
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {p : ℕ}

theorem GlobalTheory.WittRootsOfUnity.isClosed_F (hp : p.Prime) (hp0 : (p : K) ≠ 0) (hpn : ‖(p : K)‖ < 1) :
    IsClosed (F hp hp0 hpn : Set K) := by sorry
