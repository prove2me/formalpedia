-- Prove2me | Theorems.hex_6d.hex_0f.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_inv_of_isUnit_coord
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_inv_of_isUnit_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:23.930796+00:00
-- url     : https://prove2.me/theorems/6d0f774d-c6ef-5505-b4be-00eb705c6ea0
-- title:
--   Lift: exists inv of is Unit coord
-- statement:
--   The Lift construction uses the exists inv of is Unit coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftVeryAmpleSections.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftVeryAmpleSections.lean#L18-L36

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_ea.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimage
import Definitions.hex_14.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftVeryAmpleSections
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X X' : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_inv_of_isUnit_coord {N : LB X} {a : ℤ} {V : X.Opens} (x : SecOn (pw N a) V)
    (hx : ∀ k : N.ι, IsUnit (GlobalTheory.LB.coord x k)) :
    ∃ y : SecOn (pw N (-a)) V, secMulOn rfl x y = oneOn N (add_neg_cancel a) V := by sorry
