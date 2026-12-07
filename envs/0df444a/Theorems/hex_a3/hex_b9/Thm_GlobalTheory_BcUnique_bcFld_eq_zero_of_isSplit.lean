-- Prove2me | Theorems.hex_a3.hex_b9.Thm_GlobalTheory_BcUnique_bcFld_eq_zero_of_isSplit
-- name    : GlobalTheory.BcUnique.bcFld_eq_zero_of_isSplit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:27:51.257266+00:00
-- url     : https://prove2.me/theorems/a3b9e0a7-4910-5eb2-bb14-97883739acc6
-- title:
--   Bc Unique: bc Fld eq zero of is Split
-- statement:
--   The Bc Unique construction uses the bc Fld eq zero of is Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZero.lean#L24-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZero.lean#L24-L78

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_c6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
open GlobalTheory.HermFrame Filter Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.bcFld_eq_zero_of_isSplit {M : Type} [TopologicalSpace M] {n r s : ℕ} (A : HolAtlas M n) (T : HermSeq A r s)
    (hT : T.IsSplit) : bcFld T = 0 := by sorry
