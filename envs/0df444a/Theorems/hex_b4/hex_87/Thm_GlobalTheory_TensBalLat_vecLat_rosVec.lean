-- Prove2me | Theorems.hex_b4.hex_87.Thm_GlobalTheory_TensBalLat_vecLat_rosVec
-- name    : GlobalTheory.TensBalLat.vecLat_rosVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:41:32.88482+00:00
-- url     : https://prove2.me/theorems/b4875a8a-58bd-51ff-9dbc-0b650734dc1c
-- title:
--   Tens Bal Lat: vec Lat ros Vec
-- statement:
--   The Tens Bal Lat construction uses the vec Lat ros Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumPsiValuesEqTauProduct.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RosatiBalanceFormalSumPsiValuesEqTauProduct.lean#L40-L44

import Mathlib
import Definitions.hex_cc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosVec
import Definitions.hex_d0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiBalanceFormalSumPsiValuesEqTauProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.TensBalLat
open GlobalTheory.TensBal
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {r : ℕ} {W : Matrix (Fin r) (Fin r) ℤ}

theorem GlobalTheory.TensBalLat.vecLat_rosVec (T : Tens D D' W) (A A' : Matrix (Fin r) (Fin r) ℤ) (y y' : D'.X) (a : Fin 6) (i : Fin r) :
    vecLat T (rosVec A A' a i) y y' = T.xe (rosLat T A A' y y' a) i := by sorry
