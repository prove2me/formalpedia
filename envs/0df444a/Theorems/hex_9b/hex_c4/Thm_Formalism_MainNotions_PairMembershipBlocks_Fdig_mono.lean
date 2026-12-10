-- Prove2me | Theorems.hex_9b.hex_c4.Thm_Formalism_MainNotions_PairMembershipBlocks_Fdig_mono
-- name    : Formalism.MainNotions.PairMembershipBlocks.Fdig_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T06:10:11.000437+00:00
-- url     : https://prove2.me/theorems/9bc4b05d-a3ae-5625-bb50-1e4b9ebcff0a
-- title:
--   Pair Membership Blocks: Fdig mono
-- statement:
--   The Pair Membership Blocks construction uses the Fdig mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DigOKAddInl.lean#L66-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PlaneCoefficients/DigOKAddInl.lean#L66-L75

import Definitions.hex_4d.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ValuationGeOfLeAddOne
import Definitions.hex_60.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_DigOKAddInl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} (Dt : SignedChainData p O r J)

theorem Formalism.MainNotions.PairMembershipBlocks.Fdig_mono (rho : (ZMod J × Fin r) × Fin r → ℕ) (mo : TL J Dt.nL r × Fin r →₀ ℕ) (c : KK O) :
    Dt.Fdig rho (monomial mo c) = if Dt.digOK rho mo then monomial (liftMon Dt mo) c else 0 := by sorry
