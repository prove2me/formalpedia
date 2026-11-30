-- Prove2me | Theorems.hex_56.hex_37.Thm_Formalism_MainNotions_G_symbolGeneratorData_good_of_span
-- name    : Formalism.MainNotions.G.symbolGeneratorData.good_of_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:37:12.366406+00:00
-- url     : https://prove2.me/theorems/56370f9b-7556-5828-8123-e790c76b926c
-- title:
--   symbol Generator Data: good of span
-- statement:
--   The symbol Generator Data construction uses the good of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L30-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/Lemma4OfRemainingStatements.lean#L30-L47

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_53.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_Lemma4OfRemainingStatements
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.good_of_span (hW1 : GeneratorSpanInclusion) (hW2 : GeneratorImageIsSymbol) (j : ℤ) (Dvj : SegRing O r K) (Gs : Set (SegRing O r K))
    (hG : ∀ P ∈ Gs, ∃ P' ∈ MGen0 X.Fr j O K, P = Dvj * P') {ξ : SegRing O r K} (hξ : ξ ∈ Submodule.span O Gs) :
    ∃ ξ' : SegRing O r K, ξ = Dvj * ξ' ∧
      MvPolynomial.map (algebraMap O (KK O)) (phSeg O K p X.Fr j ξ') ∈ X.SyS := by sorry
