-- Prove2me | Theorems.hex_98.hex_1c.Thm_GlobalTheory_LocGL_ProjLine_exists_line
-- name    : GlobalTheory.LocGL.ProjLine.exists_line
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:52:46.28113+00:00
-- url     : https://prove2.me/theorems/981cfa19-4737-5ef6-b795-3184599796a0
-- title:
--   Proj Line: exists line
-- statement:
--   The Proj Line construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L340-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyEquivContraOfChar.lean#L340-L373

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [DecidableEq k]
omit [DecidableEq k]

theorem GlobalTheory.LocGL.ProjLine.exists_line {η : kˣ →* ℂˣ} (hη : IsSmoothChar η) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (π : Representation ℂ (GL (Fin 2) k) V)
      (f : (detRep (Fin 2) η).IntertwiningMap π), Nonempty (π.Equiv (parInd pts (ofChar (detLevi pts η)))) ∧
      Function.Injective f ∧ f.range ≠ ⊤ ∧ (∀ S : Subrepresentation π, S ≤ f.range ∨ S = ⊤) ∧
      IsEmpty ((V ⧸ f.range.toSubmodule) ≃ₗ[ℂ] ℂ) := by sorry
