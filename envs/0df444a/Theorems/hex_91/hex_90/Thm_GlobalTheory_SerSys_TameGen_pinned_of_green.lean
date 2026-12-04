-- Prove2me | Theorems.hex_91.hex_90.Thm_GlobalTheory_SerSys_TameGen_pinned_of_green
-- name    : GlobalTheory.SerSys.TameGen.pinned_of_green
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:31:43.642678+00:00
-- url     : https://prove2.me/theorems/91902e13-89f6-52fa-b6c3-576825184318
-- title:
--   Tame Gen: pinned of green
-- statement:
--   The Tame Gen construction uses the pinned of green property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrincipalCongruenceFixedVectorsLeSmoothVectors.lean#L202-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PrincipalCongruenceFixedVectorsLeSmoothVectors.lean#L202-L213

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemChainVecsDet
import Definitions.hex_5d.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LabelEqOfSuppAdds
import Definitions.hex_5c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesEqProdOfParabolicInductionChainStatement
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.TameGen
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp CategoryTheory
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.SerSys.TameGen.pinned_of_green (S : Sys g) (L : LabelDatum g) {LP : Type} (ine : LP → ℂ[X]) (rec : GLRep g → LP)
    (hG : Green) (hT : TameParam L ine rec) (hS : LabelsCusp S L) : Pinned S L.teich ine rec := by sorry
