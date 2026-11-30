-- Prove2me | Theorems.hex_87.hex_99.Thm_GlobalTheory_WittRootsOfUnity_mem_W_of_norm_le
-- name    : GlobalTheory.WittRootsOfUnity.mem_W_of_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:24:37.959551+00:00
-- url     : https://prove2.me/theorems/8799658b-10af-568e-ae7d-f2d177fed928
-- title:
--   Witt Roots Of Unity: mem W of norm le
-- statement:
--   The Witt Roots Of Unity construction uses the mem W of norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L245-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemClosureRootsOfUnity.lean#L245-L259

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
omit [IsUltrametricDist K]

theorem GlobalTheory.WittRootsOfUnity.mem_W_of_norm_le (hp : p.Prime) (hp0 : (p : K) ≠ 0) (hpn : ‖(p : K)‖ < 1) (k : ℕ) :
    ∀ {x : K}, (p : K) ^ k * x ∈ W K p → ‖x‖ ≤ 1 → x ∈ W K p := by sorry
