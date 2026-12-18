-- Prove2me | Theorems.hex_9e.hex_24.Thm_GlobalTheory_Poinc_GSumInt_mem_O_of_pow_eq_one
-- name    : GlobalTheory.Poinc.GSumInt.mem_O_of_pow_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:47:48.146493+00:00
-- url     : https://prove2.me/theorems/9e24ea3a-733c-555b-9e8a-e0a13545d694
-- title:
--   GSum Int: mem O of pow eq one
-- statement:
--   The GSum Int construction uses the mem O of pow eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartsOverDividingThetaConstantIntegral.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightPartsOverDividingThetaConstantIntegral.lean#L17-L25

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WtChar
import Definitions.hex_fc.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemValueEqRootMulThetaConstantStatement
import Definitions.hex_e3.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupDividingLabelPersistsDeeperLevelStatement
import Definitions.hex_38.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPartsOverDividingThetaConstantIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.GSumInt

theorem GlobalTheory.Poinc.GSumInt.mem_O_of_pow_eq_one {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (M : RatModel o Ω)
    (hn : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z) (z : M.Z) {u : Ω} {k : ℕ} (hk : 0 < k) (hu : u ^ k = 1) :
    u ∈ M.O z := by sorry
