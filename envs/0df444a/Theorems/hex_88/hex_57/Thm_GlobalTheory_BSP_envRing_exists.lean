-- Prove2me | Theorems.hex_88.hex_57.Thm_GlobalTheory_BSP_envRing_exists
-- name    : GlobalTheory.BSP.envRing_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:50.704174+00:00
-- url     : https://prove2.me/theorems/885705fd-38df-52ad-8b4f-ae20e8b3c1f6
-- title:
--   BSP: env Ring exists
-- statement:
--   The BSP construction uses the env Ring exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L48-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L48-L155

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureAdicCompletionStatement
import Definitions.hex_60.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeltaRingHomOfDenseDeltaCommuteLocusStatement
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsAdicCompletionMapOfFgStatement
import Definitions.hex_58.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRingHomExtendIsAdicCompletionMapStatement
import Definitions.hex_80.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDeltaRingStructureQuotientSpanStatement
import Definitions.hex_fc.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DigitMonomialsBasisEnvelopeModPowStatement
import Definitions.hex_75.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticEnvelopeRelationTriangularStatement
import Definitions.hex_b2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicTopologicalBasisOfLevelBasesStatement
import Definitions.hex_c5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EnvRingExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory.BSP.EnvExist

theorem GlobalTheory.BSP.envRing_exists : ∀ (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] (D : Delta l A) (J : Ideal A)
    (d p : A), J.FG → (l : A) ∈ J → d ∈ J → IsUnit (D.δ d) → IsAdicComplete J A →
    Nonempty (EnvRing D J d p) := by sorry
