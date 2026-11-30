-- Prove2me | Theorems.hex_76.hex_f2.Thm_MassDataMassesW_NRatW_map_sub_one_mulVec
-- name    : MassDataMassesW.NRatW.map_sub_one_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:33:15.517939+00:00
-- url     : https://prove2.me/theorems/76f219c3-0193-5fc1-9b6a-ee96ca3b9831
-- title:
--   NRat W: map sub one mul Vec
-- statement:
--   The NRat W construction uses the map sub one mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L32-L41

import Definitions.hex_1e.hex_28.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_UnipotentFundamentalDomain
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_c9.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MapSubOneMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NRatW
variable {E S : Type} [Field E] [CommRing S] (ψ : E →+* S) {n r : ℕ}

theorem MassDataMassesW.NRatW.map_sub_one_mulVec (M : Matrix (Fin n) (Fin n) E) (x : Fin n → E) :
    (M.map ψ - 1) *ᵥ (fun i => ψ (x i)) = fun i => ψ (((M - 1) *ᵥ x) i) := by sorry
