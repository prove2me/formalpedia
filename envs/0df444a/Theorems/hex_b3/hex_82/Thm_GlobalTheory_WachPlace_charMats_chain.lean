-- Prove2me | Theorems.hex_b3.hex_82.Thm_GlobalTheory_WachPlace_charMats_chain
-- name    : GlobalTheory.WachPlace.charMats_chain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:19:31.947617+00:00
-- url     : https://prove2.me/theorems/b382155b-803b-5e6f-b69c-5ad3ab25242b
-- title:
--   Wach Place: char Mats chain
-- statement:
--   The Wach Place construction uses the char Mats chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOfMulEqOne.lean#L176-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOfMulEqOne.lean#L176-L272

import Mathlib
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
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
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange
open GlobalTheory GlobalTheory.WachPlace

theorem GlobalTheory.WachPlace.charMats_chain {Γ O F : Type} [Group Γ] [CommRing O] [IsDomain O] [Field F] (χ : Γ →* Oˣ) (ϖ : O) (hϖ : ϖ ≠ 0)
    (red : O →+* F) (h0 : red ϖ = 0) :
    (charMats χ ϖ).Chain red (GlobalTheory.TripleGal.rk1 χ) (fun _ => GlobalTheory.TripleGal.rk1 χ) (fun _ => 0) ![0, 1] := by sorry
