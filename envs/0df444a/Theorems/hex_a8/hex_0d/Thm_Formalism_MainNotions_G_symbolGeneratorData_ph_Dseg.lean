-- Prove2me | Theorems.hex_a8.hex_0d.Thm_Formalism_MainNotions_G_symbolGeneratorData_ph_Dseg
-- name    : Formalism.MainNotions.G.symbolGeneratorData.ph_Dseg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:56:18.525991+00:00
-- url     : https://prove2.me/theorems/a80dfe1e-5ffc-5b11-a96e-a075ffd5cdf1
-- title:
--   symbol Generator Data: ph Dseg
-- statement:
--   The symbol Generator Data construction uses the ph Dseg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L161-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/SymbolGeneratorData.lean#L161-L194

import Definitions.hex_41.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_PhProdShift
import Definitions.hex_ee.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_SymbolGeneratorData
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
local notation "AA" => MvPolynomial (TV n' (r + K)) O
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.ph_Dseg (j x : ℤ) (hx : x ∈ nonW X.Fr j) :
    ∃ h ∈ X.SS, phSeg O K p X.Fr j (Dseg X.Fr O K x) =
      X.DsO ((posOf n' x).val : ℤ) ^ (p ^ (zF X.Fr j - x).toNat) + (p : AA) * h := by sorry
