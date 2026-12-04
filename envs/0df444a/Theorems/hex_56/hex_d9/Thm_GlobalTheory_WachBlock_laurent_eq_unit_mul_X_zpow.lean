-- Prove2me | Theorems.hex_56.hex_d9.Thm_GlobalTheory_WachBlock_laurent_eq_unit_mul_X_zpow
-- name    : GlobalTheory.WachBlock.laurent_eq_unit_mul_X_zpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:07:35.248622+00:00
-- url     : https://prove2.me/theorems/56d999ff-05d1-570d-89e5-c30aee817493
-- title:
--   Wach Block: laurent eq unit mul X zpow
-- statement:
--   The Wach Block construction uses the laurent eq unit mul X zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasesBlockTriangularOfReducedEtaleFiltrat.lean#L31-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedBasesBlockTriangularOfReducedEtaleFiltrat.lean#L31-L48

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_c4.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralBlock
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedIntegralBasisStatement
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentSeriesAdaptedBasisCoordsVanishBeyondFinraStatement
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEntryOfSemilinearModSubspaceStatement
import Definitions.hex_f0.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedBasesBlockTriangularOfReducedEtaleFiltrat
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
open NumberField GlobalTheory.ExpFrame PowerSeries Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachBlock

theorem GlobalTheory.WachBlock.laurent_eq_unit_mul_X_zpow : ∀ (F : Type) [Field F] (x : LaurentSeries F), x ≠ 0 → ∃ (w : (PowerSeries F)ˣ) (k : ℤ), x = ((w : PowerSeries F) : LaurentSeries F) * ((PowerSeries.X : PowerSeries F) : LaurentSeries F) ^ k := by sorry
