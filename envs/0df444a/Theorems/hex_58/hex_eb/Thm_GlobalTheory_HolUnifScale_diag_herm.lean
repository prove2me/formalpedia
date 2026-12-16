-- Prove2me | Theorems.hex_58.hex_eb.Thm_GlobalTheory_HolUnifScale_diag_herm
-- name    : GlobalTheory.HolUnifScale.diag_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:02:45.845119+00:00
-- url     : https://prove2.me/theorems/58ebfb94-4767-5f2a-9f11-fcf9f3d57b7c
-- title:
--   Hol Unif Scale: diag herm
-- statement:
--   The Hol Unif Scale construction uses the diag herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaledUniformization.lean#L79-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RescaledUniformization.lean#L79-L81

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_b8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescaledUniformization
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.HolUnifScale
variable {g : ℕ} {A : Over (Sp ℂ)} [GrpObj A] {Lb : LB A.left}

theorem GlobalTheory.HolUnifScale.diag_herm (d : Fin g → ℝ) : (Matrix.diagonal fun j ↦ (d j : ℂ)).IsHermitian := by sorry
