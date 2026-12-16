-- Prove2me | Theorems.hex_a3.hex_05.Thm_GlobalTheory_RowVolZero_wittRankZero_embedding_mem_latticeCongruence_iff
-- name    : GlobalTheory.RowVolZero.wittRankZero_embedding_mem_latticeCongruence_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:19:54.595297+00:00
-- url     : https://prove2.me/theorems/a305ceec-7dec-5e90-9294-0479d8126c94
-- title:
--   Row Vol Zero: witt Rank Zero embedding mem lattice Congruence iff
-- statement:
--   The Row Vol Zero construction uses the witt Rank Zero embedding mem lattice Congruence iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L135-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittRankZeroEmbeddingMemLatticeCongruenceIff.lean#L135-L158

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVolZero

theorem GlobalTheory.RowVolZero.wittRankZero_embedding_mem_latticeCongruence_iff {D : D7} {S S₀ : HSp D} (d : HypDec S S₀ 0) (Λ : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
    (Λ₀ : Submodule (𝓞 D.host.E) (Fin S₀.rank → D.host.E))
    (hi : ∀ y ∈ Λ₀, d.i₀ *ᵥ y ∈ Λ) (hq : ∀ x ∈ Λ, d.q0 *ᵥ x ∈ Λ₀) (g : GA D S₀) :
    Lev.finE S (d.emb0 g) ∈ congLev D.sp.cm S.gram Λ ⊤ ↔ Lev.finE S₀ g ∈ congLev D.sp.cm S₀.gram Λ₀ ⊤ := by sorry
