-- Prove2me | Theorems.hex_6c.hex_bf.Thm_GlobalTheory_UPel_HT_unifCls_bilin
-- name    : GlobalTheory.UPel.HT.unifCls_bilin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:14:26.748937+00:00
-- url     : https://prove2.me/theorems/6cbfdfbd-0423-56b0-93e8-a3abde5d1947
-- title:
--   HT: unif Cls bilin
-- statement:
--   The HT construction uses the unif Cls bilin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L150-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedComplexFibreMarkedLatticeClass.lean#L150-L176

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFormTwoSmulAndKerStatement
import Definitions.hex_44.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingComplexValueUniqueStatement
import Definitions.hex_e6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedComplexFibreMarkedLatticeClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.unifCls_bilin {L : Type} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (E : LinearMap.BilinForm ℤ L) (hE : ∀ x, E x = 0 → x = 0) :
    ∃ k : ℕ, 0 < k ∧ ∀ f : L →ₗ[ℤ] ℤ, ∃ a, E a = k • f := by sorry
