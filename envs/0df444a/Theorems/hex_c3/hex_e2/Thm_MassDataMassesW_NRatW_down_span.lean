-- Prove2me | Theorems.hex_c3.hex_e2.Thm_MassDataMassesW_NRatW_down_span
-- name    : MassDataMassesW.NRatW.down_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:34:36.558084+00:00
-- url     : https://prove2.me/theorems/c3e2fe98-5dfd-5fb7-b362-2796b0fdf315
-- title:
--   NRat W: down span
-- statement:
--   The NRat W construction uses the down span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L43-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L43-L89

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

theorem MassDataMassesW.NRatW.down_span (hψ : Function.Injective ψ) (e K : Fin r → Fin n → E)
    (hK : ∀ c b, ∑ j, K c j * e b j = if c = b then 1 else 0) (s : Set (Fin r)) (w : Fin n → E)
    (hw : (fun i => ψ (w i)) ∈ Submodule.span S ((fun b i => ψ (e b i)) '' s)) :
    w ∈ Submodule.span E (e '' s) := by sorry
