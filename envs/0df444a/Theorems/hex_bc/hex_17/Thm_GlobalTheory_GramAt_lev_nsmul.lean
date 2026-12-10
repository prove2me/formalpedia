-- Prove2me | Theorems.hex_bc.hex_17.Thm_GlobalTheory_GramAt_lev_nsmul
-- name    : GlobalTheory.GramAt.lev_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T05:10:30.961493+00:00
-- url     : https://prove2.me/theorems/bc17b3c6-e265-5fbe-aca7-da4cd422941c
-- title:
--   Gram At: lev nsmul
-- statement:
--   The Gram At construction uses the lev nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushEquivPolPull.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushEquivPolPull.lean#L28-L31

import Mathlib
import Definitions.hex_b7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEqOneComplex
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_ee.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushEquivPolPull
import Theorems.hex_99.hex_c1.Thm_GlobalTheory_HTLat_TatePerfect_lev_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GramAt
variable {p : ℕ} {M : Type} [CommGroup M]

theorem GlobalTheory.GramAt.lev_nsmul (N : ℕ) (t : Tate p M) (n : ℕ) : (N • t).lev n = t.lev n ^ N := by sorry
