-- Prove2me | Theorems.hex_6b.hex_ed.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_fn_zero
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_fn_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:57:53.669528+00:00
-- url     : https://prove2.me/theorems/6bedccce-4a1f-5b1a-b4b9-4ef7959e031e
-- title:
--   Lift: exists fn zero
-- statement:
--   The Lift construction uses the exists fn zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L278-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L278-L293

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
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
variable {X : Scheme.{0}} {N : LB X}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_fn_zero (hN : N.IsLB) {a : ℤ} (ha : a = 0) {W : X.Opens} (x : SecOn (pw N a) W) :
    ∃ g : Γ(X, W), ∀ i : N.ι,
      (GlobalTheory.LB.coord (L := pw N a) x i : Γ(X, W ⊓ N.U i)) = rs X inf_le_left g := by sorry
