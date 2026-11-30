-- Prove2me | Theorems.hex_7c.hex_84.Thm_GlobalTheory_T_partialZetaDenomSumBound_of_local_bounds
-- name    : GlobalTheory.T.partialZetaDenomSumBound_of_local_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:46:29.096321+00:00
-- url     : https://prove2.me/theorems/7c844b8e-d3ac-51e7-a537-02782e0ee7df
-- title:
--   T: partial Zeta Denom Sum Bound of local bounds
-- statement:
--   The T construction uses the partial Zeta Denom Sum Bound of local bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenomSumBoundOfLocalBoundsStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaDenomSumBoundOfLocalBoundsStatement.lean#L10-L12

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBounds
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_81.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaDenomSumBoundOfLocalBoundsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.partialZetaDenomSumBound_of_local_bounds : ∀ {F : Type} [Field F] [NumberField F], Formalism.PairingDivisionLocalBalance.CESum → ∀ (k : ℕ) (z : ClassGroup (𝓞 F) → ℚ), 2 ≤ k → 16 ≤ finrank ℚ F * k →
    (∀ l : ℕ, l.Prime → cE z l ≤ finrank ℚ F * padicValNat l 2 + Formalism.PairingDivisionLocalBalance.mE l (finrank ℚ F * k)) → SumBound k z := by sorry
