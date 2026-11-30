-- Prove2me | Theorems.hex_6f.hex_cc.Thm_Formalism_MainNotions_Pf14_w_ne
-- name    : Formalism.MainNotions.Pf14.w_ne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:46.5597+00:00
-- url     : https://prove2.me/theorems/6fcc401b-0286-52a3-9baf-e355d6a125ed
-- title:
--   Pf14: w ne
-- statement:
--   The Pf14 construction uses the w ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L98-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L98-L100

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)

theorem Formalism.MainNotions.Pf14.w_ne : algebraMap O (KK O) X.S.w ≠ 0 := by sorry
