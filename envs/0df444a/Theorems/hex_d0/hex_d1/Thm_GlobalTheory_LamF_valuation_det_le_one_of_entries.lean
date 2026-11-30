-- Prove2me | Theorems.hex_d0.hex_d1.Thm_GlobalTheory_LamF_valuation_det_le_one_of_entries
-- name    : GlobalTheory.LamF.valuation_det_le_one_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:24:22.997123+00:00
-- url     : https://prove2.me/theorems/d0d1226a-97e4-5fea-81d6-96f3eb4ab5b2
-- title:
--   Lam F: valuation det le one of entries
-- statement:
--   The Lam F construction uses the valuation det le one of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ValuationDetLeOneOfEntries.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ValuationDetLeOneOfEntries.lean#L14-L24

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_bb.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralOfLocalGeneratorStatement
import Definitions.hex_4f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationDetLeOneOfEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF

theorem GlobalTheory.LamF.valuation_det_le_one_of_entries {K G J : Type} [Field K] [LinearOrderedCommGroupWithZero G]
    [Fintype J] [DecidableEq J] (v : Valuation K G) (N : Matrix J J K) (h : ∀ i j, v (N i j) ≤ 1) :
    v N.det ≤ 1 := by sorry
