-- Prove2me | Theorems.hex_ba.hex_6c.Thm_GlobalTheory_PMon_FrameEquiv_fr_add
-- name    : GlobalTheory.PMon.FrameEquiv.fr_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:54.006011+00:00
-- url     : https://prove2.me/theorems/ba6c4045-8655-527d-8d62-2fc10807d4b3
-- title:
--   Frame Equiv: fr add
-- statement:
--   The Frame Equiv construction uses the fr add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamIffFramedGaloisRepresentation.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamIffFramedGaloisRepresentation.lean#L30-L33

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_33.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBdRPlusFrameOfPeriodMatrixStatement
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_a2.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamIffFramedGaloisRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.FrameEquiv
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.PMon.FrameEquiv.fr_add (a b : ℕ) (c : ↥(MaximalUnramifiedExtension l)) : fr l (a + b) c = fr l a (fr l b c) := by sorry
