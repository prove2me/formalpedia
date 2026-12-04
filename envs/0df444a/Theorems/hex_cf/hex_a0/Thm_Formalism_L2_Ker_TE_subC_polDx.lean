-- Prove2me | Theorems.hex_cf.hex_a0.Thm_Formalism_L2_Ker_TE_subC_polDx
-- name    : Formalism.L2.Ker.TE.subC_polDx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:36.484767+00:00
-- url     : https://prove2.me/theorems/cfa09219-0288-5da9-bcb0-b272774f2b01
-- title:
--   TE: sub C pol Dx
-- statement:
--   The TE construction uses the sub C pol Dx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L166-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L166-L181

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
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
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.TE
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.subC_polDx (cD : ι → ℂ) (g : ι → Matrix (Fin a) (Fin a) ℂ) (h : ι → Matrix (Fin b) (Fin b) ℂ) (y' : ι × Fin b × Fin b → ℂ) :
    (subC g h).comp (polDx (a := a) cD y') =
      (polDx (a := a) cD fun v => ∑ β, h v.1 v.2.1 β * y' (v.1, β, v.2.2)).comp (Formalism.GradedWeylDivisibility.blockAct ℂ g) := by sorry
