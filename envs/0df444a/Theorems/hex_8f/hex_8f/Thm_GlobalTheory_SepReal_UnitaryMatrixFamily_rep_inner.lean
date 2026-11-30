-- Prove2me | Theorems.hex_8f.hex_8f.Thm_GlobalTheory_SepReal_UnitaryMatrixFamily_rep_inner
-- name    : GlobalTheory.SepReal.UnitaryMatrixFamily.rep_inner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:18:58.611117+00:00
-- url     : https://prove2.me/theorems/8f8f8dbc-d42b-56e9-97a1-f5d2a0c89951
-- title:
--   Unitary Matrix Family: rep inner
-- statement:
--   The Unitary Matrix Family construction uses the rep inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CoefficientProjection.lean#L51-L54

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.UnitaryMatrixFamily
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.SepReal.UnitaryMatrixFamily.rep_inner (hσ : IsURepOn (UJset ε) σ) (a : UJ ε) (x y : H) :
    ⟪σ (umat a) x, σ (umat a) y⟫_ℂ = ⟪x, y⟫_ℂ := by sorry
