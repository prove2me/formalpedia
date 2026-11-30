-- Prove2me | Theorems.hex_5a.hex_df.Thm_Formalism_MainNotions_UnusedSlot33_SlopeTestRemainingChoices_sigmaOf_fix_K
-- name    : Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.sigmaOf_fix_K
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:50:55.112241+00:00
-- url     : https://prove2.me/theorems/5adf03df-ae3d-5c76-b0fd-5e13e6442b37
-- title:
--   Slope Test Remaining Choices: sigma Of fix K
-- statement:
--   The Slope Test Remaining Choices construction uses the sigma Of fix K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SecondPropositionEveryLocalisation.lean#L96-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SecondPropositionEveryLocalisation.lean#L96-L114

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_b8.hex_0e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SecondPropositionEveryLocalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.TwoAdicCyclotomicDecomposition
open Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices
variable (D : D7)

theorem Formalism.MainNotions.UnusedSlot33.SlopeTestRemainingChoices.sigmaOf_fix_K (g : D.R.GG) (hg : g ∈ D.R.Psi) (x : D.host.E) (hx : x ∈ D.host.K) :
    D.host.sigmaOf g x = x := by sorry
