-- Prove2me | Theorems.hex_b0.hex_81.Thm_GlobalTheory_FieldPair_eq_zero_of_eval_mem_maximalIdeal
-- name    : GlobalTheory.FieldPair.eq_zero_of_eval_mem_maximalIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:54:39.497967+00:00
-- url     : https://prove2.me/theorems/b081dfa9-2f3d-56b8-86d5-30728de40d47
-- title:
--   Field Pair: eq zero of eval mem maximal Ideal
-- statement:
--   The Field Pair construction uses the eq zero of eval mem maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisUniformiserConsResidualLifts.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranscendenceBasisUniformiserConsResidualLifts.lean#L20-L50

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
import Definitions.hex_ef.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdjKltOfLtDisc
import Definitions.hex_2e.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOrdDFormUniformiserCons
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranscendenceBasisUniformiserConsResidualLifts
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair
open IsLocalRing Polynomial

theorem GlobalTheory.FieldPair.eq_zero_of_eval_mem_maximalIdeal {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {f : R} (hf0 : f ≠ 0) (hfm : f ∈ maximalIdeal R) (p : R[X])
    (hu : ∀ i, p.coeff i ≠ 0 → IsUnit (p.coeff i)) (he : p.eval f = 0) : p = 0 := by sorry
