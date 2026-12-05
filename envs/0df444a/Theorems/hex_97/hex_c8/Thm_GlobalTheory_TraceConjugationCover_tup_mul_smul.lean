-- Prove2me | Theorems.hex_97.hex_c8.Thm_GlobalTheory_TraceConjugationCover_tup_mul_smul
-- name    : GlobalTheory.TraceConjugationCover.tup_mul_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:45:00.457825+00:00
-- url     : https://prove2.me/theorems/97c82673-68d5-5333-bb75-24694aa41f65
-- title:
--   Trace Conjugation Cover: tup mul smul
-- statement:
--   The Trace Conjugation Cover construction uses the tup mul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaledProductSpanLatticeStableGaloisRepTuple.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScaledProductSpanLatticeStableGaloisRepTuple.lean#L14-L19

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_0b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaledProductSpanLatticeStableGaloisRepTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.TraceConjugationCover

theorem GlobalTheory.TraceConjugationCover.tup_mul_smul {l : ℕ} [Fact l.Prime] {Γ : Type} [Group Γ] {a m : ℕ}
    (ρs : Fin m → (Γ →* GL (Fin a) (Om l))) (g : Γ) (c : ℤ_[l]) (x : Fin m → Matrix (Fin a) (Fin a) (Om l)) :
    tup ρs g * (c • x) = c • (tup ρs g * x) := by sorry
