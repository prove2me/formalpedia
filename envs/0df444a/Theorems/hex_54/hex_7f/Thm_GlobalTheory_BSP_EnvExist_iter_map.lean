-- Prove2me | Theorems.hex_54.hex_7f.Thm_GlobalTheory_BSP_EnvExist_iter_map
-- name    : GlobalTheory.BSP.EnvExist.iter_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:24:49.494068+00:00
-- url     : https://prove2.me/theorems/547fb4a2-cb26-584a-b9c2-fde0f3ff02be
-- title:
--   Env Exist: iter map
-- statement:
--   The Env Exist construction uses the iter map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EnvRingExists.lean#L21-L25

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EnvExist
variable {l : ℕ}

theorem GlobalTheory.BSP.EnvExist.iter_map {A B : Type} [CommRing A] [CommRing B] {D : Delta l A} {D' : Delta l B} {g : A →+* B}
    (hg : IsδMap D D' g) (n : ℕ) (x : A) : g (D.δ^[n] x) = D'.δ^[n] (g x) := by sorry
