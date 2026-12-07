-- Prove2me | Theorems.hex_48.hex_e1.Thm_GlobalTheory_PMon_fr_zero_apply
-- name    : GlobalTheory.PMon.fr_zero_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:07.420642+00:00
-- url     : https://prove2.me/theorems/48e1fa08-83eb-5f5a-806e-87386ba6db1a
-- title:
--   PMon: fr zero apply
-- statement:
--   The PMon construction uses the fr zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightZeroPotentiallySemistableOfSenTheorem.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeightZeroPotentiallySemistableOfSenTheorem.lean#L13-L16

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugatesStatement
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenAdmissibleRepresentationFiniteInertiaStatement
import Definitions.hex_db.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsThetaDeRhamFilZeroSurjectiveStatement
import Definitions.hex_0e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteInertiaImpliesPotSemistableProofStatement
import Definitions.hex_b4.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightZeroPotentiallySemistableOfSenTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.PMon

theorem GlobalTheory.PMon.fr_zero_apply (l : ℕ) [Fact l.Prime] (c : ↥(MaximalUnramifiedExtension l)) : fr l 0 c = c := by sorry
