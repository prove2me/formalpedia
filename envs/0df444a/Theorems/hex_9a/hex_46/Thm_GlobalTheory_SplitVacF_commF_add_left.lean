-- Prove2me | Theorems.hex_9a.hex_46.Thm_GlobalTheory_SplitVacF_commF_add_left
-- name    : GlobalTheory.SplitVacF.commF_add_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:21:48.655503+00:00
-- url     : https://prove2.me/theorems/9a46f020-a417-54e7-8157-c08b8aa52449
-- title:
--   Split Vac F: comm F add left
-- statement:
--   The Split Vac F construction uses the comm F add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L141-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L141-L145

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOrthogonalFiniteCoverStatement
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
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
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitVacF
open GlobalTheory.SplitInvFormF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E} {xi0 : E}
  {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.SplitVacF.commF_add_left (u u' y : WOF F E nS nT) :
    commF σ JS JT xi0 ψ (u + u') y = commF σ JS JT xi0 ψ u y * commF σ JS JT xi0 ψ u' y := by sorry
