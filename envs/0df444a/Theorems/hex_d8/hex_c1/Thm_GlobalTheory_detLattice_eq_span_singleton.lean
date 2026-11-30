-- Prove2me | Theorems.hex_d8.hex_c1.Thm_GlobalTheory_detLattice_eq_span_singleton
-- name    : GlobalTheory.detLattice_eq_span_singleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:20:37.996595+00:00
-- url     : https://prove2.me/theorems/d8c1a5b9-b592-434c-941a-d4d56bae1312
-- title:
--   Global Theory: det Lattice eq span singleton
-- statement:
--   The Global Theory construction uses the det Lattice eq span singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLatticePrincipal.lean#L12-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeterminantLatticePrincipal.lean#L12-L28

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_93.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenProjectionQuotientLatticeStatement
import Definitions.hex_99.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpanningImageLatticeStatement
import Definitions.hex_48.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerSpanOfLatticeStatement
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTopFinrankOneStatement
import Definitions.hex_2b.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneLatticeSpanSingletonStatement
import Definitions.hex_0f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantLatticePrincipal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory

theorem GlobalTheory.detLattice_eq_span_singleton : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] (Λ : Type) [CommRing Λ] (h N : ℕ), v.Integers O → ∀ (ρ : Λ → Matrix (Fin h) (Fin h) O) (τ : Λ →+* O), iSupIndep (fun σ : Λ →+* O => eig C ρ σ) → (⨆ σ : Λ →+* O, eig C ρ σ) = ⊤ → Module.finrank C (eig C ρ τ) = N → Module.finrank C (detLine C ρ τ N) = 1 ∧ ∃ w : detLine C ρ τ N, w ≠ 0 ∧ detLattice C ρ τ N = Submodule.span O {w} := by sorry
