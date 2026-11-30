-- Prove2me | Theorems.hex_da.hex_32.Thm_GlobalTheory_DiffQuot_dsig_skew
-- name    : GlobalTheory.DiffQuot.dsig_skew
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:54:13.802456+00:00
-- url     : https://prove2.me/theorems/da32359f-308f-5e07-b21a-2951f295f1d2
-- title:
--   Diff Quot: dsig skew
-- statement:
--   The Diff Quot construction uses the dsig skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L143-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DiffQuotientBesselMapTendsto.lean#L143-L167

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_c0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsDenseInvariantStatement
import Definitions.hex_ee.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EquivariantSubspace
import Definitions.hex_27.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_AnaHpartUnique
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_f1.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiffQuotientBesselMapTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf Filter Topology
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.DiffQuot
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
omit [CompleteSpace H]

theorem GlobalTheory.DiffQuot.dsig_skew {σ : Mat k r → (H →L[ℂ] H)} (hσ : IsURepOn (GG k r) σ) {v w : H} {X : Mat k r}
    (hv : IsSmoothVec σ v) (hw : IsSmoothVec σ w) (hX : InLieHpk k r X) :
    ⟪dsig σ X v, w⟫_ℂ = -⟪v, dsig σ X w⟫_ℂ := by sorry
