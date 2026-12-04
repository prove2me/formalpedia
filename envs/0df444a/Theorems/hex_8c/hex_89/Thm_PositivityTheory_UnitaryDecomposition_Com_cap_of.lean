-- Prove2me | Theorems.hex_8c.hex_89.Thm_PositivityTheory_UnitaryDecomposition_Com_cap_of
-- name    : PositivityTheory.UnitaryDecomposition.Com.cap_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:30:11.803249+00:00
-- url     : https://prove2.me/theorems/8c89a829-8358-5b72-884f-b8ee1412dcbc
-- title:
--   Com: cap of
-- statement:
--   The Com construction uses the cap of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/OneLeDiff.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/OneLeDiff.lean#L13-L22

import Definitions.hex_79.hex_2a.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_RootOfNe
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_7e.hex_29.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_OneLeDiff
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.DSIC Formalism.FourierDecayAlt.P.CapelliAbstractCharacter

theorem PositivityTheory.UnitaryDecomposition.Com.cap_of {m : ℕ} {ε : Fin m → Bool} {lam : Fin m → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {π : Matrix (Fin m) (Fin m) ℂ → (H →L[ℂ] H)} (hl : Formalism.QuantumDeterminants.IsHCParam lam) (hπ : Formalism.MainNotions.S.IsDS ε lam π)
    {S : Submodule ℂ H} {E : Fin m → Fin m → Module.End ℂ S} (hS : IsSmMod ε π S E) (u : ℂ) (v : S) :
    qdet E u v = (∏ j, (u + ((lam j : ℂ) - ((m : ℂ) - 1) / 2))) • v := by sorry
