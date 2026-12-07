-- Prove2me | Theorems.hex_d6.hex_fc.Thm_GlobalTheory_JSW_MirPatch_cut_operators
-- name    : GlobalTheory.JSW.MirPatch.cut_operators
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:50.554862+00:00
-- url     : https://prove2.me/theorems/d6fc0ea3-2199-512d-a00c-ab4da3e45909
-- title:
--   Mir Patch: cut operators
-- statement:
--   The Mir Patch construction uses the cut operators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCutOperatorsMirabolicFinitePlaces.lean#L49-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCutOperatorsMirabolicFinitePlaces.lean#L49-L82

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_82.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemCell
import Definitions.hex_41.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSupportComp
import Definitions.hex_eb.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerIndicatorCutMulOpenSubgroupStatement
import Definitions.hex_bc.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWhittakerCutInductionStepOfOpenSubgroupStatement
import Definitions.hex_82.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCutoffsOfRestrictionCutoffsStatement
import Definitions.hex_36.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlaceStandardCharLocallyConstantNontrivialStatement
import Definitions.hex_95.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MirabolicCellFiniteUnionLocalDoubleCosetsStatement
import Definitions.hex_53.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositeCutOperatorsProductLocalCellsMirabolicStatement
import Definitions.hex_29.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCutOperatorsMirabolicFinitePlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory.JSW.Cut

theorem GlobalTheory.JSW.MirPatch.cut_operators : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (m : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))) (K : Subgroup (GL (Fin (m + 1)) (Af E))), IsOpen (K : Set (GL (Fin (m + 1)) (Af E))) → IsCompact (K : Set (GL (Fin (m + 1)) (Af E))) → ∀ q : GA E (m + 1), ∃ (n : ℕ) (h : Fin n → GA E (m + 1)) (c : Fin n → ℂ), (∀ i, h i ∈ GlobalTheory.JSW.supS E (m + 1) S) ∧ ∀ W : GA E (m + 1) → ℂ, (∀ u ∈ GlobalTheory.JSW.NA E (m + 1), ∀ g, W (u * g) = GlobalTheory.JSW.psiN u * W g) → (∀ u ∈ K, ∀ g, W (g * finGL E (m + 1) u) = W g) → ∀ p ∈ GlobalTheory.JSW.mirS E S m, ∑ i, c i * W (p * h i) = (GlobalTheory.JSW.MirPatch.cell K q).indicator W p := by sorry
