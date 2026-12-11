-- Prove2me | Theorems.hex_d3.hex_9b.Thm_Formalism_MainNotions_Proposition5Numerics_noAt
-- name    : Formalism.MainNotions.Proposition5Numerics.noAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T14:56:42.608196+00:00
-- url     : https://prove2.me/theorems/d39bcbed-3242-53ce-8193-d2f16e6548b2
-- title:
--   Proposition5 Numerics: no At
-- statement:
--   The Proposition5 Numerics construction uses the no At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/VBBMonomialOne.lean#L28-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/VBBMonomialOne.lean#L28-L107

import Definitions.hex_be.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FactorLeProductSeven
import Definitions.hex_76.hex_56.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_VBBMonomialOne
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.Proposition5Numerics.noAt (D : Formalism.BasicNotions.D7) (p : ℕ) [hpF : Fact p.Prime] {n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (S : UniformizedDVR p O) (w : O) (hw2 : w ^ 2 = (p : O))
    (hDA : DigAbs p O) (Fr : Frames n' r) {J : ℕ} [NeZero J] (cP : ℕ) (Dt : SignedChainData p O r J) :
    NoAt (K := K) p O Fr cP Dt := by sorry
