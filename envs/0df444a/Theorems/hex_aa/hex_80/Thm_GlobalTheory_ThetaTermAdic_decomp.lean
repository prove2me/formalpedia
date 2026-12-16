-- Prove2me | Theorems.hex_aa.hex_80.Thm_GlobalTheory_ThetaTermAdic_decomp
-- name    : GlobalTheory.ThetaTermAdic.decomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:21:29.525272+00:00
-- url     : https://prove2.me/theorems/aa80bbb8-354a-530e-8cab-7373c01cd5ef
-- title:
--   Theta Term Adic: decomp
-- statement:
--   The Theta Term Adic construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsTorsionPointFiniteAdicCombinatio.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsTorsionPointFiniteAdicCombinatio.lean#L20-L34

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_28.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermSmulAddDecompositionStatement
import Definitions.hex_26.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCoeffsTendstoZeroStatement
import Definitions.hex_62.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralGaugeFiniteExtensionStatement
import Definitions.hex_d2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSeriesTermsTorsionPointFiniteAdicCombinatio
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrTanAlg_decomp
import Theorems.hex_1c.hex_12.Thm_GlobalTheory_KS_EpsBundle_decomp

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
open GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaTermAdic

theorem GlobalTheory.ThetaTermAdic.decomp (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (m : ℕ) (hm : 0 < m) :
    ∃ (mu rh : X → X), (Set.range rh).Finite ∧ ∀ χ, χ = m • mu χ + rh χ := by sorry
