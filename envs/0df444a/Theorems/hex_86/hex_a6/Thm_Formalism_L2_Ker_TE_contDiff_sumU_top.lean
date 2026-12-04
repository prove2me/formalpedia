-- Prove2me | Theorems.hex_86.hex_a6.Thm_Formalism_L2_Ker_TE_contDiff_sumU_top
-- name    : Formalism.L2.Ker.TE.contDiff_sumU_top
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:28:29.818726+00:00
-- url     : https://prove2.me/theorems/86a68113-4642-547e-9100-2d4f8caef701
-- title:
--   TE: cont Diff sum U top
-- statement:
--   The TE construction uses the cont Diff sum U top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPStepCIff.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/ThEquivPStepCIff.lean#L24-L27

import Mathlib
import Definitions.hex_b9.hex_83.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPOf
import Definitions.hex_79.hex_f5.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_ThEquivPStepCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.contDiff_sumU_top (H : Sesq (VCx ι a b)) (α : VCx ι a b → ℂ) (S : Finset (VCx ι a b)) (F : VCx ι a b → ℂ)
    (hF : ContDiff ℂ ⊤ F) : ContDiff ℂ ⊤ (sumU H α S F) := by sorry
