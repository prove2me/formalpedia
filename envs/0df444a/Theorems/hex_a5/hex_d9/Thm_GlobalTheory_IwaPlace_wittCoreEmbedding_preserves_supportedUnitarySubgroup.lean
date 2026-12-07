-- Prove2me | Theorems.hex_a5.hex_d9.Thm_GlobalTheory_IwaPlace_wittCoreEmbedding_preserves_supportedUnitarySubgroup
-- name    : GlobalTheory.IwaPlace.wittCoreEmbedding_preserves_supportedUnitarySubgroup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T20:59:52.179786+00:00
-- url     : https://prove2.me/theorems/a5d97f12-fc02-5a66-9c16-3b8e6035b44d
-- title:
--   Iwa Place: witt Core Embedding preserves supported Unitary Subgroup
-- statement:
--   The Iwa Place construction uses the witt Core Embedding preserves supported Unitary Subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittCoreEmbeddingPreservesSupportedUnitarySubgro.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WittCoreEmbeddingPreservesSupportedUnitarySubgro.lean#L43-L53

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel Matrix
open GlobalTheory GlobalTheory.IwaPlace
variable {D : D7}

theorem GlobalTheory.IwaPlace.wittCoreEmbedding_preserves_supportedUnitarySubgroup {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {P : Pl D → Prop} {γ : GA D S₀}
    (hγ : γ ∈ grpAt S₀ P) : d.emb0 γ ∈ grpAt S P := by sorry
