-- Prove2me | Theorems.hex_9f.hex_f2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PositiveSignKForm_IsPosSign_unique
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PositiveSignKForm.IsPosSign.unique
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:39:25.22372+00:00
-- url     : https://prove2.me/theorems/9ff23aa7-167d-561c-ba72-412327aa1971
-- title:
--   Is Pos Sign: unique
-- statement:
--   The Is Pos Sign construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/PositiveSignKForm.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/PositiveSignKForm.lean#L23-L29

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_cf.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_PositiveSignKForm
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PositiveSignKForm
open GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PositiveSignKForm.IsPosSign.unique {D : Datum H} [Nontrivial D.La] {ε ε' : ℤˣ} (h : IsPosSign D ε) (h' : IsPosSign D ε') :
    ε = ε' := by sorry
