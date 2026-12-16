-- Prove2me | Theorems.hex_79.hex_ce.Thm_GlobalTheory_CechPer_OfCover_fderiv_congr_on
-- name    : GlobalTheory.CechPer.OfCover.fderiv_congr_on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:52.575886+00:00
-- url     : https://prove2.me/theorems/79ce496e-b498-5bed-92e6-44af183bc9a0
-- title:
--   Of Cover: fderiv congr on
-- statement:
--   The Of Cover construction uses the fderiv congr on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechClassOfQuasiPeriodicHolomorphicCover.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCechClassOfQuasiPeriodicHolomorphicCover.lean#L19-L21

import Mathlib
import Definitions.hex_85.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechDeRhamClassOfQuasiPeriodicFunctionsStatement
import Definitions.hex_d8.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRegularSectionOfRegularDifferencesStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegOfPeriodicOfIsRegSubStatement
import Definitions.hex_d5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularFderivConstantVectorUniformisedStatement
import Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedOfLocallyStatement
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRegularOnOpenUniformisedSubalgebraRestrictStatement
import Definitions.hex_a1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPreimageValueRulesStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCechClassOfQuasiPeriodicHolomorphicCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
open Filter Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer GlobalTheory.CechPer.OfCover

theorem GlobalTheory.CechPer.OfCover.fderiv_congr_on {g : ℕ} {S : Set (Fin g → ℂ)} (hS : IsOpen S) {f f' : (Fin g → ℂ) → ℂ}
    (e : ∀ z ∈ S, f z = f' z) {z : Fin g → ℂ} (hz : z ∈ S) : fderiv ℂ f z = fderiv ℂ f' z := by sorry
