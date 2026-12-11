-- Prove2me | Theorems.hex_b7.hex_af.Thm_Formalism_MainNotions_Proposition5Numerics_XXb_deg_mul
-- name    : Formalism.MainNotions.Proposition5Numerics.XXb.deg_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:46:14.617288+00:00
-- url     : https://prove2.me/theorems/b7aff232-f22f-51d0-85b3-05a8770a3680
-- title:
--   XXb: deg mul
-- statement:
--   The XXb construction uses the deg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ThresholdGeOddPosition.lean#L170-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ThresholdGeOddPosition.lean#L170-L205

import Definitions.hex_b2.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosULeIff
import Definitions.hex_46.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PosTLSurj
import Definitions.hex_ce.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ThresholdGeOddPosition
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.Proposition5Numerics.XXb
variable {O : Type} [CommRing O] {r K : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.XXb.deg_mul (A : MvPolynomial (ℤ × Fin r) O) (B : MvPolynomial (ℤ × Fin K) O) (mm : ℤ × Fin (r + K) →₀ ℕ)
    (hmm : mm ∈ (plEmb O r K A * nmEmb O r K B).support) :
    ∃ ua ∈ A.support, ∃ ub ∈ B.support, ∀ x, (∀ c : Fin r, mm (x, Fin.castAdd K c) = ua (x, c)) ∧
      ∀ c : Fin K, mm (x, Fin.natAdd r c) = ub (x, c) := by sorry
