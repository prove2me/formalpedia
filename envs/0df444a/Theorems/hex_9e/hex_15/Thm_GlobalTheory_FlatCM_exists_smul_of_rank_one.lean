-- Prove2me | Theorems.hex_9e.hex_15.Thm_GlobalTheory_FlatCM_exists_smul_of_rank_one
-- name    : GlobalTheory.FlatCM.exists_smul_of_rank_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:25:16.81888+00:00
-- url     : https://prove2.me/theorems/9e155d0f-7f0e-5120-9fc0-76d81452309e
-- title:
--   Flat CM: exists smul of rank one
-- statement:
--   The Flat CM construction uses the exists smul of rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOne.lean#L48-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmulOfRankOne.lean#L48-L66

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM Polynomial

theorem GlobalTheory.FlatCM.exists_smul_of_rank_one (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H)
    (h : D.p + D.q = 1) (γ : D.La →+ D.La) (hγ : ∀ (s : 𝓞 E) (x : D.La), γ (s • x) = s • γ x) :
    ∃ g : 𝓞 E, ∀ x, γ x = g • x := by sorry
