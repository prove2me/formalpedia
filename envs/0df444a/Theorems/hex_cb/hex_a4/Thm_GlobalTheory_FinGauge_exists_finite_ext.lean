-- Prove2me | Theorems.hex_cb.hex_a4.Thm_GlobalTheory_FinGauge_exists_finite_ext
-- name    : GlobalTheory.FinGauge.exists_finite_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:00.11385+00:00
-- url     : https://prove2.me/theorems/cba4fa4a-692a-59db-bb82-0b79fe108324
-- title:
--   Fin Gauge: exists finite ext
-- statement:
--   The Fin Gauge construction uses the exists finite ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGaugeFiniteExtension.lean#L134-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralGaugeFiniteExtension.lean#L134-L156

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_b4.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNumOf
import Definitions.hex_43.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIntegralGauge
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_de.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IntegralGaugeValuesAreValuationUnits
import Definitions.hex_e9.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BasisValueAtOrigin
import Definitions.hex_86.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgClosurePointFactorsThroughFiniteLocalSubalgebStatement
import Definitions.hex_d1.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGaugeFiniteExtension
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.FinGauge
open GlobalTheory.Ex

theorem GlobalTheory.FinGauge.exists_finite_ext (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (hR : Base R) (D : DegPre R)
    (x : TF (R := R) (Kb R) ⟶ D.P.A) (m : ℕ) (hm : IsUnit (m : R)) (z : 𝟙_ (Over (Sp R)) ⟶ D.P.A)
    (hx : x ^ m = toUnit _ ≫ z) : ∃ S : Subalgebra R (Kb R), Module.Finite R S ∧ IsLocalRing S ∧
      ∃ x₀ : Sp S ⟶ D.P.A.left, x₀ ≫ D.P.A.hom = spMap (algebraMap R S) ∧ spMap (S.val : S →+* Kb R) ≫ x₀ = x.left := by sorry
