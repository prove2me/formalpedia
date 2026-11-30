-- Prove2me | Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW
-- name    : Formalism.MainNotions.Gaps.T0.LocDat.Ok.toW
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:57:51.387891+00:00
-- url     : https://prove2.me/theorems/b23c87e4-db6d-5830-8b52-7633d52ef922
-- title:
--   Ok: to W
-- statement:
--   The Ok construction uses the to W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L167-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L167-L170

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Formalism.MainNotions.Gaps.T0.LocDat
variable {X : PJ D B P j} {ka : WeightFamilies.Wt D j} {la : HeightOneSpectrum (𝓞 B.KO)} (L : LocDat X ka la)
variable {L}

theorem Formalism.MainNotions.Gaps.T0.LocDat.Ok.toW {S : Scal B} {wL wF : WeightFamilies.Wt D j} {T e : ℕ} (h : L.Ok S wL wF T e) :
    L.OkW S wL wF T e := by sorry
