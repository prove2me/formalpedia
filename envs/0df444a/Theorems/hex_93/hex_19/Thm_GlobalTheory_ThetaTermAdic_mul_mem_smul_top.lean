-- Prove2me | Theorems.hex_93.hex_19.Thm_GlobalTheory_ThetaTermAdic_mul_mem_smul_top
-- name    : GlobalTheory.ThetaTermAdic.mul_mem_smul_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:25:15.978492+00:00
-- url     : https://prove2.me/theorems/9319bd54-a08f-50b8-9bc1-de89659dcb81
-- title:
--   Theta Term Adic: mul mem smul top
-- statement:
--   The Theta Term Adic construction uses the mul mem smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsTorsionPointFiniteAdicCombinatio.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSeriesTermsTorsionPointFiniteAdicCombinatio.lean#L36-L39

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

theorem GlobalTheory.ThetaTermAdic.mul_mem_smul_top {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (a s : S)
    (hs : s ∈ (I • ⊤ : Submodule R S)) : a * s ∈ (I • ⊤ : Submodule R S) := by sorry
