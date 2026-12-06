-- Prove2me | Theorems.hex_bf.hex_b4.Thm_GlobalTheory_SplitVacF_heisOF_nsmul_fix
-- name    : GlobalTheory.SplitVacF.heisOF_nsmul_fix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:38.399287+00:00
-- url     : https://prove2.me/theorems/bfb4a75f-df58-56be-8319-c95a8929bd4c
-- title:
--   Split Vac F: heis OF nsmul fix
-- statement:
--   The Split Vac F construction uses the heis OF nsmul fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L189-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceThetaFunctionVacuumConjugatePlace.lean#L189-L193

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_5a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOrthogonalFiniteCoverStatement
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceThetaFunctionVacuumConjugatePlace
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem GlobalTheory.SplitVacF.heisOF_nsmul_fix {e : AEF F E} (he : IsSplitIdemF σ e) {x : WOF F E nS nT} (hx : x ∈ conjHalf σ e nS nT)
    {f : WOF F E nS nT → ℂ} (hf : heisOF σ JS JT xi0 ψ x f = f) (n : ℕ) : heisOF σ JS JT xi0 ψ (n • x) f = f := by sorry
