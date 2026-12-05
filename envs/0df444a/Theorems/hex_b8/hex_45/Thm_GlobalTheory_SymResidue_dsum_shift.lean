-- Prove2me | Theorems.hex_b8.hex_45.Thm_GlobalTheory_SymResidue_dsum_shift
-- name    : GlobalTheory.SymResidue.dsum_shift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:25:57.412477+00:00
-- url     : https://prove2.me/theorems/b8458a23-8d64-5d40-9b82-4901aef8261e
-- title:
--   Sym Residue: dsum shift
-- statement:
--   The Sym Residue construction uses the dsum shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelCharacterByResidueCharacter.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SymLevelCharacterByResidueCharacter.lean#L8-L22

import Mathlib
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PhiTopAgree
import Definitions.hex_3d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelCharacterByResidueCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.SymBridge
noncomputable section
open GlobalTheory GlobalTheory.SymResidue

theorem GlobalTheory.SymResidue.dsum_shift {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = (i : ℕ) + 1 then f i j else 0) =
      ∑ i ∈ Finset.range (n - 1), f i (i + 1) := by sorry
