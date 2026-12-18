-- Prove2me | Theorems.hex_7c.hex_4a.Thm_GlobalTheory_UChart_SepBModel_sepAtB_tate
-- name    : GlobalTheory.UChart.SepBModel.sepAtB_tate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:05:53.955571+00:00
-- url     : https://prove2.me/theorems/7c4a5588-322e-5dd0-80bf-5d8d63463e4d
-- title:
--   Sep BModel: sep At B tate
-- statement:
--   The Sep BModel construction uses the sep At B tate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusMemOfSepAtBTate.lean#L171-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/TorusMemOfSepAtBTate.lean#L171-L177

import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_fa.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusMemOfSepAtBTate
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UChart GlobalTheory.UChart.SepBModel
open InhTate

theorem GlobalTheory.UChart.SepBModel.sepAtB_tate (τ₀ : Gens tatePre) :
    SepAtB tatePre τ₀ (Sum.elim ![PowerSeries.X] ![onePlus.val]) (PowerSeries.constantCoeff (R := ℚ)) ⊤ ∧
      ¬ SepAtB tatePre τ₀ (Sum.elim ![PowerSeries.X] ![onePlus.val])
        (algebraMap InhTate.R (FractionRing InhTate.R)) ⊤ := by sorry
