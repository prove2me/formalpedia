-- Prove2me | Theorems.hex_9f.hex_ef.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_chart
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:22:46.680828+00:00
-- url     : https://prove2.me/theorems/9fef3557-3116-518d-98af-afd6434f3888
-- title:
--   Lift: exists chart
-- statement:
--   The Lift construction uses the exists chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftSectionsNonvanishing.lean#L54-L56

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart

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

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_chart {M : LB X} (hM : M.IsLB) (p : X) : ∃ i, p ∈ M.U i := by sorry
