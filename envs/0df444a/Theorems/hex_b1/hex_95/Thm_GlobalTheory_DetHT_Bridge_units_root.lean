-- Prove2me | Theorems.hex_b1.hex_95.Thm_GlobalTheory_DetHT_Bridge_units_root
-- name    : GlobalTheory.DetHT.Bridge.units_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:48:44.988843+00:00
-- url     : https://prove2.me/theorems/b195768c-fe96-5708-b8be-38643a08d26d
-- title:
--   Bridge: units root
-- statement:
--   The Bridge construction uses the units root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectingStatement.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectingStatement.lean#L34-L37

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_58.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackTangentCombination
import Definitions.hex_76.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToOverSurjective
import Definitions.hex_e0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTateWeil
import Definitions.hex_e7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfPowEqOne
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLatHTIffNormTanEvLe
import Definitions.hex_a9.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectingStatement
import Theorems.hex_46.hex_44.Thm_GlobalTheory_CharWeil_units_root
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry NumberField MonObj
open scoped NNReal TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.FlatModel GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.Bridge
variable {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]

theorem GlobalTheory.DetHT.Bridge.units_root [IsAlgClosed C] (hv : v.Integers O) (n : ℕ) (hn : n ≠ 0) (a : Oˣ) : ∃ b : Oˣ, b ^ n = a := by sorry
