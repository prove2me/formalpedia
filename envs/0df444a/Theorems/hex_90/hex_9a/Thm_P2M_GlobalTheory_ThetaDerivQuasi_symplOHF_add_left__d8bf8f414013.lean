-- Prove2me | Theorems.hex_90.hex_9a.Thm_P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_left__d8bf8f414013
-- name    : P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_left__d8bf8f414013
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:13:20.603836+00:00
-- url     : https://prove2.me/theorems/909a04c2-8a5d-5495-a4e3-c0bc366fac20
-- title:
--   P2 M Global Theory Theta Deriv Quasi sympl OHF add left  d8bf8f414013: P2 M Global Theory Theta Deriv Quasi sympl OHF add left  d8bf8f414013
-- statement:
--   The P2 M Global Theory Theta Deriv Quasi sympl OHF add left  d8bf8f414013 construction uses the P2 M Global Theory Theta Deriv Quasi sympl OHF add left  d8bf8f414013 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivHeisenbergCMThetaQuasiInvariantRational.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivHeisenbergCMThetaQuasiInvariantRational.lean#L17-L20

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_24.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivHeisenbergCMThetaQuasiInvariantRational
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
open GlobalTheory GlobalTheory.ThetaDerivQuasi
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_left__d8bf8f414013 (σ : E →ₐ[F] E) {nS nT : ℕ} (JS : Matrix (Fin nS) (Fin nS) E)
    (JT : Matrix (Fin nT) (Fin nT) E) (xi0 : E) (x x' y : WOF F E nS nT) :
    symplOHF σ JS JT xi0 (x + x') y = symplOHF σ JS JT xi0 x y + symplOHF σ JS JT xi0 x' y := by sorry

alias «GlobalTheory».«ThetaDerivQuasi».«symplOHF_add_left'» := P2M_GlobalTheory_ThetaDerivQuasi_symplOHF_add_left__d8bf8f414013
