-- Prove2me | Theorems.hex_a5.hex_d5.Thm_GlobalTheory_FibreCorr_isNoetherianRing_O
-- name    : GlobalTheory.FibreCorr.isNoetherianRing_O
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:00:08.764748+00:00
-- url     : https://prove2.me/theorems/a5d52aa3-3bff-556e-8efd-aa24983d6dc9
-- title:
--   Fibre Corr: is Noetherian Ring O
-- statement:
--   The Fibre Corr construction uses the is Noetherian Ring O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonUnitAtOfNotIsUnit.lean#L127-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonUnitAtOfNotIsUnit.lean#L127-L131

import Mathlib
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_8f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonUnitAtOfNotIsUnit
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_23.hex_13.Thm_GlobalTheory_ZH_RatModel_isNoetherianRing_O

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.FibreCorr
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M₁ M : RatModel o Ω} {π : M.Z ⟶ M₁.Z}
variable (hπ : M₁.IsHom M (AlgHom.id o Ω) π)
variable {hπ}

theorem GlobalTheory.FibreCorr.isNoetherianRing_O [ArithBase o Ω] (M : RatModel o Ω) (z : M.Z) : IsNoetherianRing (M.O z) := by sorry
