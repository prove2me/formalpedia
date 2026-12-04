-- Prove2me | Theorems.hex_8c.hex_d0.Thm_GlobalTheory_JetPoint_point_int
-- name    : GlobalTheory.JetPoint.point_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:10:34.692826+00:00
-- url     : https://prove2.me/theorems/8cd06351-0d8b-5018-900e-0e30c9f07593
-- title:
--   Jet Point: point int
-- statement:
--   The Jet Point construction uses the point int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L246-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsMulOfApprox.lean#L246-L273

import Mathlib
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_0a.hex_61.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RenameMemDualWeyl
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_7a.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDenOfValLeOne
import Definitions.hex_7e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValDetLe
import Definitions.hex_7c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemExtLatOfMemLocP
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.JetPoint
open Formalism.GradedWeylDivisibility (blockAct)
variable {K L Γ : Type} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ] {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetPoint.point_int (v : Valuation L Γ) (σ : K →+* L) (hab : a ≤ b) (e s' : ι → ℤ) (n : ι → ℕ)
    (hn : ∀ τ, (n τ : ℤ) = e τ + s' τ) (B : ι → GL (Fin a) K) (BW : ι → GL (Fin b) K)
    (ap : ι → Matrix (Fin a) (Fin b) L)
    (hA : ∀ τ i j, v (((((B τ)⁻¹ : GL (Fin a) K) : Matrix (Fin a) (Fin a) K).map σ * ap τ *
      (BW τ : Matrix (Fin b) (Fin b) K).map σ) i j) ≤ 1)
    (F : Pol K ι a) (hF : ∀ m, v (σ (((∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ e τ) •
      blockAct K (fun τ => (B τ : Matrix (Fin a) (Fin a) K)) F).coeff m)) ≤ 1) :
    ∃ Z : Pol L ι b, (∀ m, v (Z.coeff m) ≤ 1) ∧
      blockAct L (fun τ => (BW τ : Matrix (Fin b) (Fin b) K).map σ) (substAdj hab ap (map σ (sharp n F))) =
        σ (∏ τ, (B τ : Matrix (Fin a) (Fin a) K).det ^ s' τ) • Z := by sorry
