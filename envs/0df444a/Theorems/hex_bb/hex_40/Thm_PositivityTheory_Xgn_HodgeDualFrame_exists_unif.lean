-- Prove2me | Theorems.hex_bb.hex_40.Thm_PositivityTheory_Xgn_HodgeDualFrame_exists_unif
-- name    : PositivityTheory.Xgn.HodgeDualFrame.exists_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:59:51.073266+00:00
-- url     : https://prove2.me/theorems/bb4096d1-b25c-4217-8754-85d66f967592
-- title:
--   Hodge Dual Frame: exists unif
-- statement:
--   The Hodge Dual Frame construction uses the exists unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HodgeDualFrameExists.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/HodgeDualFrameExists.lean#L23-L28

import Mathlib
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_33.hex_9c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeDualFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeDualFrame

theorem PositivityTheory.Xgn.HodgeDualFrame.exists_unif {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] {R : Subalgebra O Ω} {f : Ω}
    (hf : f ∈ R) {m : ℕ} (a : Fin m → Ω) (h : ∀ q, ∃ n : ℕ, f ^ n * a q ∈ R) :
    ∃ n : ℕ, ∀ q, f ^ n * a q ∈ R := by sorry
