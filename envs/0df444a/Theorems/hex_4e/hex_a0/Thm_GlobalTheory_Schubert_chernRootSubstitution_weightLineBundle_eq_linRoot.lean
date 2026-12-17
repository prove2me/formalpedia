-- Prove2me | Theorems.hex_4e.hex_a0.Thm_GlobalTheory_Schubert_chernRootSubstitution_weightLineBundle_eq_linRoot
-- name    : GlobalTheory.Schubert.chernRootSubstitution_weightLineBundle_eq_linRoot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:20.852199+00:00
-- url     : https://prove2.me/theorems/4ea0d8ea-e30f-5cd3-acea-7b2b616e143c
-- title:
--   Schubert: chern Root Substitution weight Line Bundle eq lin Root
-- statement:
--   The Schubert construction uses the chern Root Substitution weight Line Bundle eq lin Root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernRootSubstitutionWeightLineBundleEqLinRoot.lean#L46-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChernRootSubstitutionWeightLineBundleEqLinRoot.lean#L46-L75

import Mathlib
import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_c6.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernRootSubstitutionWeightLineBundleEqLinRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
open GlobalTheory GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Schubert.chernRootSubstitution_weightLineBundle_eq_linRoot (H : Host E) (Dw : Datum H) (la : GlobalTheory.AllWt.Weight Dw) :
    flagMap Dw (∑ x : GlobalTheory.GoodMetric.Root Dw.mult,
        MvPolynomial.C (-(GlobalTheory.AllWt.exOf Dw la 0 (some x) : ℝ)) * MvPolynomial.X x) =
      Formalism.DegreeFormula.linRoot (fun τ i => (la τ i : ℝ)) := by sorry
