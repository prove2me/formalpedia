-- Prove2me | Theorems.hex_a5.hex_cd.Thm_GlobalTheory_Decompl_dvd_iff_crd
-- name    : GlobalTheory.Decompl.dvd_iff_crd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:03:20.857662+00:00
-- url     : https://prove2.me/theorems/a5cddeaa-12db-52bb-8b76-9393ece6cf0b
-- title:
--   Decompl: dvd iff crd
-- statement:
--   The Decompl construction uses the dvd iff crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L205-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoeffZeroEqZeroIff.lean#L205-L214

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Decompl.dvd_iff_crd (LL : FinExt l) (x : RW LL) :
    (∃ r, x = (l : RW LL) * r) ↔ ∀ i, (crd (basisO LL) i x).coeff 0 = 0 := by sorry
