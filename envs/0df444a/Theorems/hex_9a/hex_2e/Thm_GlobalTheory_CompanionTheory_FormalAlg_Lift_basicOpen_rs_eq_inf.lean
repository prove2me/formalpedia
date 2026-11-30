-- Prove2me | Theorems.hex_9a.hex_2e.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_basicOpen_rs_eq_inf
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.basicOpen_rs_eq_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:21:00.472836+00:00
-- url     : https://prove2.me/theorems/9a2e5a46-7c73-41fc-9de2-76d60bb110b5
-- title:
--   Lift: basic Open rs eq inf
-- statement:
--   The Lift construction uses the basic Open rs eq inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L22-L24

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
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.basicOpen_rs_eq_inf {U W : X.Opens} (h : W ≤ U) (x : Γ(X, U)) :
    X.basicOpen (rs X h x) = W ⊓ X.basicOpen x := by sorry
