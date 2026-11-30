-- Prove2me | Theorems.hex_92.hex_63.Thm_MassDataMassesW_NRatW_up_span
-- name    : MassDataMassesW.NRatW.up_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:33:15.85151+00:00
-- url     : https://prove2.me/theorems/9263e7d1-344e-5edb-925d-cf116c5506ff
-- title:
--   NRat W: up span
-- statement:
--   The NRat W construction uses the up span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L15-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L15-L30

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

theorem MassDataMassesW.NRatW.up_span (e : Fin r → Fin n → E) (s : Set (Fin r)) {w : Fin n → E}
    (hw : w ∈ Submodule.span E (e '' s)) :
    (fun i => ψ (w i)) ∈ Submodule.span S ((fun b i => ψ (e b i)) '' s) := by sorry
