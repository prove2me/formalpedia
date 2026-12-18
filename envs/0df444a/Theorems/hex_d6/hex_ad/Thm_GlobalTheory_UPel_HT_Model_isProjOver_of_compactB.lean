-- Prove2me | Theorems.hex_d6.hex_ad.Thm_GlobalTheory_UPel_HT_Model_isProjOver_of_compactB
-- name    : GlobalTheory.UPel.HT.Model.isProjOver_of_compactB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:08:20.493164+00:00
-- url     : https://prove2.me/theorems/d6ad52ff-b274-5c7d-a035-64f460db8af6
-- title:
--   Model: is Proj Over of compact B
-- statement:
--   The Model construction uses the is Proj Over of compact B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProjOverOfCompactB.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProjOverOfCompactB.lean#L10-L14

import Mathlib
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompactBIffCompact
import Definitions.hex_02.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelIsProperOfCompactStatement
import Definitions.hex_5e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfIsQProjOverOfIsProper
import Definitions.hex_06.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProjOverOfCompactB
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.Model.isProjOver_of_compactB (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R]
    [IsDomain R] [CharZero R] [IsNoetherianRing R] (b : Base D R) (N : ℕ) (_hN : 3 ≤ N) (_hNp : N.Coprime p)
    (hD : D.CompactB) (M : Model b N) : IsProjOver M.s := by sorry
