-- Prove2me | Theorems.hex_87.hex_b6.Thm_GlobalTheory_DblBox_fundDomain_measure_lt_top_of_cocompact
-- name    : GlobalTheory.DblBox.fundDomain_measure_lt_top_of_cocompact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:14:54.577476+00:00
-- url     : https://prove2.me/theorems/87b6415d-514b-54b7-9d30-79cfb5d7ee38
-- title:
--   Dbl Box: fund Domain measure lt top of cocompact
-- statement:
--   The Dbl Box construction uses the fund Domain measure lt top of cocompact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainProductHaarLattice.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainProductHaarLattice.lean#L13-L19

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_9b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainProductHaarLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.DblBox

theorem GlobalTheory.DblBox.fundDomain_measure_lt_top_of_cocompact {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {Γ : Subgroup G} [Countable Γ] {μ : Measure G} [μ.IsHaarMeasure]
    {𝓕 C : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hC : IsCompact C) (hc : ∀ g, ∃ γ ∈ Γ, ∃ c ∈ C, g = γ * c) :
    μ 𝓕 < ⊤ := by sorry
