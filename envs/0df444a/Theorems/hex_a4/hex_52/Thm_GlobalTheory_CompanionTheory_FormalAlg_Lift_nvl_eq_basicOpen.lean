-- Prove2me | Theorems.hex_a4.hex_52.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_eq_basicOpen
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_eq_basicOpen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:22:46.84868+00:00
-- url     : https://prove2.me/theorems/a4521f76-2585-5b28-9c0e-814b5711727a
-- title:
--   Lift: nvl eq basic Open
-- statement:
--   The Lift construction uses the nvl eq basic Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L364-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L364-L373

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
variable {X : Scheme.{0}} {N : LB X} {d : ℤ} {V : X.Opens}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_eq_basicOpen (hN : N.IsLB) {c : ℤ} {W : X.Opens} (x : SecOn (pw N c) W) (g : Γ(X, W))
    (u : ∀ i : N.ι, Γ(X, W ⊓ N.U i)ˣ)
    (hx : ∀ i : N.ι, cd x i =
      rs X inf_le_left g * (u i : Γ(X, W ⊓ N.U i))) : nvl x = X.basicOpen g := by sorry
