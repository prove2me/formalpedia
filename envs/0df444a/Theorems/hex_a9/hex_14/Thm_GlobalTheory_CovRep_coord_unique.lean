-- Prove2me | Theorems.hex_a9.hex_14.Thm_GlobalTheory_CovRep_coord_unique
-- name    : GlobalTheory.CovRep.coord_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T22:47:58.299388+00:00
-- url     : https://prove2.me/theorems/a9147543-3a4c-573c-8558-75657ba3020a
-- title:
--   Cov Rep: coord unique
-- statement:
--   The Cov Rep construction uses the coord unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousRepOfMatrixTuplePadicBasis.lean#L19-L29

import Mathlib
import Definitions.hex_03.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TupMemLatT
import Definitions.hex_08.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousRepOfMatrixTuplePadicBasis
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
open GlobalTheory GlobalTheory.CovRep
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CovRep.coord_unique {m a d' : ℕ} {bb : Fin d' → Fin m → Matrix (Fin a) (Fin a) (Om l)}
    (hli : LinearIndependent ℚ_[l] bb) {z z' : Fin d' → ℤ_[l]}
    (h : ∑ s, zOm l (z s) • bb s = ∑ s, zOm l (z' s) • bb s) : z = z' := by sorry
