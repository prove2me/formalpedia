-- Prove2me | Theorems.hex_9d.hex_f0.Thm_GlobalTheory_NL_ZgAll_eq_top_of_closed
-- name    : GlobalTheory.NL.ZgAll.eq_top_of_closed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:18:22.533374+00:00
-- url     : https://prove2.me/theorems/9df0ec4b-fef7-5d83-843b-a6e80f95ee2e
-- title:
--   Zg All: eq top of closed
-- statement:
--   The Zg All construction uses the eq top of closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZgFormula.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ZgFormula.lean#L13-L28

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusSubOneWittTensorLatticeSurjectiveFixed
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Definitions.hex_9f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueFits
import Definitions.hex_5b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiWachLatticeClosedWeakStatement
import Definitions.hex_68.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZgFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.ZgAll

theorem GlobalTheory.NL.ZgAll.eq_top_of_closed {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    (lam : G →* Multiplicative ℤ_[l]) (hlam : Continuous lam) (g₀ : G)
    (h₀ : lam g₀ = Multiplicative.ofAdd 1) (S : Subgroup G) (hS : IsClosed (S : Set G))
    (hker : ∀ h, lam h = 1 → h ∈ S) (hg₀ : g₀ ∈ S) (g : G) : g ∈ S := by sorry
