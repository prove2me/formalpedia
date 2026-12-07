-- Prove2me | Theorems.hex_b3.hex_10.Thm_GlobalTheory_HeisLineDiffF_continuous_symplOHF
-- name    : GlobalTheory.HeisLineDiffF.continuous_symplOHF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T22:35:00.176407+00:00
-- url     : https://prove2.me/theorems/b310b3f2-08a8-5e71-9958-af55aa0107b1
-- title:
--   Heis Line Diff F: continuous sympl OHF
-- statement:
--   The Heis Line Diff F construction uses the continuous sympl OHF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtZeroHeisenbergCMRealLineTheta.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtZeroHeisenbergCMRealLineTheta.lean#L85-L93

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_59.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtZeroHeisenbergCMRealLineTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.HeisLineDiffF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
attribute [local instance] GlobalTheory.HeisLineDiffF.isModTopAEF
attribute [local instance] GlobalTheory.HeisLineDiffF._p2m_local_instance_660a7eb21d_21
attribute [local instance] GlobalTheory.HeisLineDiffF.topRingAEF
variable (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E)

theorem GlobalTheory.HeisLineDiffF.continuous_symplOHF (ξ₀ : E) (w : WOF F E nS nT) {X : Type} [TopologicalSpace X] {y : X → WOF F E nS nT}
    (hy : Continuous y) : Continuous fun t => symplOHF σ JS JT ξ₀ w (y t) := by sorry
