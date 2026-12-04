-- Prove2me | Theorems.hex_a4.hex_fc.Thm_Formalism_L2_Col_oneIdx_clauses
-- name    : Formalism.L2.Col.oneIdx_clauses
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:18:57.288998+00:00
-- url     : https://prove2.me/theorems/a4fc4aea-7bc2-5e0a-a3b3-65cfd3b269ab
-- title:
--   Col: one Idx clauses
-- statement:
--   The Col construction uses the one Idx clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOne.lean#L49-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainOne.lean#L49-L64

import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e9.hex_9b.Def_Formalism_LocalToGlobal_Columns_ChainOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
variable {Ch sel mu cst Λ}

theorem Formalism.L2.Col.oneIdx_clauses {m2 : ℕ} (h : OneCosetSym Ch sel mu cst Λ m2) (hn : NonVanSym Ch sel mu cst m2) :
    (∀ i, i < m2 → ∀ (b : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1)) (P : rowSG Pr sel mu),
      ∃ al : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β i,
        FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h i al P) ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h (i + 1) b P)) ∧
    (∀ i, i < m2 → ∀ b b' : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1), b = b') ∧
    (∀ i, i < m2 → ∀ hh : rowSG Pr sel mu → AutY X R (i + 1),
      (∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → hh P ∈ stabL X.E _ (lamYat (Pr := Pr) (i + 1) P.1)) →
      (∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → (∀ x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1, (hh P)⁻¹ x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1 ∧ ((qOf P.1 : X.E) ^ (i + 1)) • (hh P) x ∈ lamYat (Pr := Pr) (R := R) (i + 1) P.1)) →
      (∀ P, ∃ al : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β i, FiniteSumNonzeroLargeDepth Ch sel mu cst i P ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h i al P) (hh P)) →
      ∃ b : (oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).β (i + 1),
        ∀ P, SameDC (Pr := Pr) cst.sharp (i + 1) P.1 ((oneIdx Λ (QE sel (mu : Chr X.F X.E X.K)) m2).h (i + 1) b P) (hh P)) := by sorry
