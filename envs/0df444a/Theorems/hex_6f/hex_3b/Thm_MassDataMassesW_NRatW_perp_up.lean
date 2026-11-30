-- Prove2me | Theorems.hex_6f.hex_3b.Thm_MassDataMassesW_NRatW_perp_up
-- name    : MassDataMassesW.NRatW.perp_up
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:33:13.574728+00:00
-- url     : https://prove2.me/theorems/6f3b71af-228a-51f0-a6ea-a7b69649d089
-- title:
--   NRat W: perp up
-- statement:
--   The NRat W construction uses the perp up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L91-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MapSubOneMulVec.lean#L91-L133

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

theorem MassDataMassesW.NRatW.perp_up (M : Matrix (Fin n) (Fin n) E) (e f K : Fin r → Fin n → E)
    (hKf : ∀ a b, ∑ j, K a j * f b j = if a = b then 1 else 0)
    (hrat : ∀ y : Fin n → E, (∀ a, ∑ j, K a j * y j = 0) →
      (M - 1) *ᵥ y ∈ Submodule.span E (Set.range e))
    (y : Fin n → S) (hy : ∀ a, ∑ j, ψ (K a j) * y j = 0) :
    (M.map ψ - 1) *ᵥ y ∈ Submodule.span S (Set.range fun b i => ψ (e b i)) := by sorry
