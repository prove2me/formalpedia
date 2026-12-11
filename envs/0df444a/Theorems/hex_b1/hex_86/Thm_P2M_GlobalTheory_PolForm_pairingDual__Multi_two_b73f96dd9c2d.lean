-- Prove2me | Theorems.hex_b1.hex_86.Thm_P2M_GlobalTheory_PolForm_pairingDual__Multi_two_b73f96dd9c2d
-- name    : P2M_GlobalTheory_PolForm_pairingDual__Multi_two_b73f96dd9c2d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-11T05:51:47.875352+00:00
-- url     : https://prove2.me/theorems/b1860c2f-7287-5603-abcb-30901e599feb
-- title:
--   P2 M Global Theory Pol Form pairing Dual  Multi two b73f96dd9c2d: P2 M Global Theory Pol Form pairing Dual  Multi two b73f96dd9c2d
-- statement:
--   The P2 M Global Theory Pol Form pairing Dual  Multi two b73f96dd9c2d construction uses the P2 M Global Theory Pol Form pairing Dual  Multi two b73f96dd9c2d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernEqSumCupInvariantForms.lean#L24-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FirstChernEqSumCupInvariantForms.lean#L24-L30

import Mathlib
import Definitions.hex_75.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapCompDualMap
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_f9.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernEqSumCupInvariantForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechKS
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolForm

theorem P2M_GlobalTheory_PolForm_pairingDual__Multi_two_b73f96dd9c2d {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Fin 2 → Module.Dual K V) (u v : V) :
    exteriorPower.pairingDual K V 2 (exteriorPower.ιMulti K 2 f) (exteriorPower.ιMulti K 2 ![u, v]) =
      f 0 u * f 1 v - f 0 v * f 1 u := by sorry

alias «GlobalTheory».«PolForm».«pairingDual_ιMulti_two» := P2M_GlobalTheory_PolForm_pairingDual__Multi_two_b73f96dd9c2d
