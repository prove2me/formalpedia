-- Prove2me | Theorems.hex_d4.hex_91.Thm_GlobalTheory_HTGlueLie_mem_glueFil_of_crd
-- name    : GlobalTheory.HTGlueLie.mem_glueFil_of_crd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T01:23:05.799517+00:00
-- url     : https://prove2.me/theorems/d491686b-0511-5703-8d1b-bbf0719d8770
-- title:
--   HTGlue Lie: mem glue Fil of crd
-- statement:
--   The HTGlue Lie construction uses the mem glue Fil of crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationLieCondition.lean#L153-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystalGluedHodgeGraphFiltrationLieCondition.lean#L153-L164

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_5e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArtinianRingTsze
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationOrderStable
import Definitions.hex_d7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltrationStatement
import Definitions.hex_a4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystalGluedHodgeGraphFiltrationLieCondition
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HTGlueLie
variable {k : Type} [Field k] {d : ℕ} (A₀ : Over (Sp k)) [GrpObj A₀]

theorem GlobalTheory.HTGlueLie.mem_glueFil_of_crd (f : Fin d → (HdR A₀ →ₗ[k] HdR A₀)) (u : CrysC k d A₀)
    (h0 : crd A₀ (TrivSqZeroExt.fstHom k k (Fin d → k)).toLinearMap u ∈ Fil A₀)
    (h1 : ∀ j, crd A₀ (LinearMap.proj j ∘ₗ TrivSqZeroExt.sndHom k (Fin d → k)) u -
      f j (crd A₀ (TrivSqZeroExt.fstHom k k (Fin d → k)).toLinearMap u) ∈ Fil A₀) :
    u ∈ GlobalTheory.HTGlue.glueFil A₀ f := by sorry
