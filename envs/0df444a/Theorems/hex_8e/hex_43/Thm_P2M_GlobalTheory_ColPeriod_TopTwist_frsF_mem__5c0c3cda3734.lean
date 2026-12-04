-- Prove2me | Theorems.hex_8e.hex_43.Thm_P2M_GlobalTheory_ColPeriod_TopTwist_frsF_mem__5c0c3cda3734
-- name    : P2M_GlobalTheory_ColPeriod_TopTwist_frsF_mem__5c0c3cda3734
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:45:07.226928+00:00
-- url     : https://prove2.me/theorems/8e4353c6-ad59-592f-a4e2-ae0798877fc1
-- title:
--   P2 M Global Theory Col Period Top Twist frs F mem  5c0c3cda3734: P2 M Global Theory Col Period Top Twist frs F mem  5c0c3cda3734
-- statement:
--   The P2 M Global Theory Col Period Top Twist frs F mem  5c0c3cda3734 construction uses the P2 M Global Theory Col Period Top Twist frs F mem  5c0c3cda3734 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfPow.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfPow.lean#L131-L138

import Mathlib
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastTwoStepsGuarded
import Definitions.hex_21.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.TopStep GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator GlobalTheory.LastSteps
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod GlobalTheory.ColPeriod.TopTwist
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem P2M_GlobalTheory_ColPeriod_TopTwist_frsF_mem__5c0c3cda3734 {u : Pr.Word} {j : ℕ} (p : ChPt (R := R) sel mu u j) (P : rowSG Pr sel mu) (hP : P.1 ∉ Pr.vGs)
    (x : Sp X.E (R.N j)) : frsF sel mu p P x ∈ localization₂ P.1.asIdeal p.deco.1.N ↔ x ∈ stdAt X.E (R.N j) P.1 := by sorry

alias «GlobalTheory».«ColPeriod».«TopTwist».«frsF_mem'» := P2M_GlobalTheory_ColPeriod_TopTwist_frsF_mem__5c0c3cda3734
