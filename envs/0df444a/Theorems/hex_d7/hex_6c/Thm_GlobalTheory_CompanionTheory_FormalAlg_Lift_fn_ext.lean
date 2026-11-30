-- Prove2me | Theorems.hex_d7.hex_6c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_fn_ext
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.fn_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:10.004406+00:00
-- url     : https://prove2.me/theorems/d76caabe-daae-5486-89c6-25af88113c93
-- title:
--   Lift: fn ext
-- statement:
--   The Lift construction uses the fn ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L273-L276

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

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.fn_ext (hN : N.IsLB) {W : X.Opens} {g g' : Γ(X, W)}
    (h : ∀ i, rs X (inf_le_left : W ⊓ N.U i ≤ W) g = rs X inf_le_left g') : g = g' := by sorry
