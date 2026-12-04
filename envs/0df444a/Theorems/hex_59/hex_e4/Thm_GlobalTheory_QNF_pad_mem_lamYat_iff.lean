-- Prove2me | Theorems.hex_59.hex_e4.Thm_GlobalTheory_QNF_pad_mem_lamYat_iff
-- name    : GlobalTheory.QNF.pad_mem_lamYat_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:34.854337+00:00
-- url     : https://prove2.me/theorems/59e4d960-ce5d-51e8-82d9-37c00d8f9a7c
-- title:
--   QNF: pad mem lam Yat iff
-- statement:
--   The QNF construction uses the pad mem lam Yat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L64-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ToLinNfMatEqSumNfGen.lean#L64-L75

import Mathlib
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IdxMatNF
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_b5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ToLinNfMatEqSumNfGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.QNF
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm
variable {X : Fields} {Pr : Primes X} {R : Ranks}

theorem GlobalTheory.QNF.pad_mem_lamYat_iff {j : ℕ} {P : HeightOneSpectrum (𝓞 X.E)} (hP : P ∉ Pr.vGs) (z : Fin (R.N j) → X.E) :
    (fun l : Fin (R.N j + cOf R j) => if h : l.1 < R.N j then z ⟨l.1, h⟩ else 0) ∈ lamYat (Pr := Pr) (R := R) j P ↔
      z ∈ stdAt X.E (R.N j) P := by sorry
