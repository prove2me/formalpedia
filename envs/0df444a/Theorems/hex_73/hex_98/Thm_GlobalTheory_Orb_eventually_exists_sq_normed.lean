-- Prove2me | Theorems.hex_73.hex_98.Thm_GlobalTheory_Orb_eventually_exists_sq_normed
-- name    : GlobalTheory.Orb.eventually_exists_sq_normed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T09:13:55.541258+00:00
-- url     : https://prove2.me/theorems/7398dbd9-0696-5b47-9ab6-3cd1c944d902
-- title:
--   Orb: eventually exists sq normed
-- statement:
--   The Orb construction uses the eventually exists sq normed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L145-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean#L145-L159

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {k : Type} [NontriviallyNormedField k] [CompleteSpace k]

theorem GlobalTheory.Orb.eventually_exists_sq_normed {V : Type} [NormedAddCommGroup V] [NormedSpace k V] [FiniteDimensional k V]
    (h2 : (2 : k) ≠ 0) (B : V →ₗ[k] V →ₗ[k] V) {e : V} (hl : ∀ v, B e v = v) (hr : ∀ v, B v e = v) :
    ∀ᶠ l in 𝓝 e, ∃ z, B z z = l := by sorry
