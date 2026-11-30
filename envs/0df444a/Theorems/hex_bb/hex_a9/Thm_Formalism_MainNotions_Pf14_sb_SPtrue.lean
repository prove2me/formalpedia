-- Prove2me | Theorems.hex_bb.hex_a9.Thm_Formalism_MainNotions_Pf14_sb_SPtrue
-- name    : Formalism.MainNotions.Pf14.sb_SPtrue
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:36:33.655148+00:00
-- url     : https://prove2.me/theorems/bba90a77-1f8c-5f2e-8345-96dfc9f1147d
-- title:
--   Pf14: sb SPtrue
-- statement:
--   The Pf14 construction uses the sb SPtrue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L121-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ScaleEdges/ExistsPolFamilyOfMemGenOfVsDegLe.lean#L121-L130

import Definitions.hex_95.hex_e5.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_LeviInductionForms
import Definitions.hex_ad.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ExistsPolFamilyOfMemGenOfVsDegLe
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

theorem Formalism.MainNotions.Pf14.sb_SPtrue (c' : ℕ) : X.sb (SPtrue p n' O X.Fr X.hH.2.2.1 X.g c' X.Q) = X.fixedSymbolFactor c' * X.DkQ := by sorry
