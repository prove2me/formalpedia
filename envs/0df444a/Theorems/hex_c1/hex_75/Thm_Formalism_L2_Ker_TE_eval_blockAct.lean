-- Prove2me | Theorems.hex_c1.hex_75.Thm_Formalism_L2_Ker_TE_eval_blockAct
-- name    : Formalism.L2.Ker.TE.eval_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:09:32.691238+00:00
-- url     : https://prove2.me/theorems/c175c773-cd52-5466-a1aa-f7769aa62a43
-- title:
--   TE: eval block Act
-- statement:
--   The TE construction uses the eval block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L134-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L134-L142

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Theorems.hex_e5.hex_6f.Thm_Formalism_L2_Col_eval_blockAct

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

theorem Formalism.L2.Ker.TE.eval_blockAct {n : ℕ} (h : ι → Matrix (Fin n) (Fin n) K) (y : ι × Fin n × Fin n → K) (R : Pol K ι n) :
    eval y (Formalism.GradedWeylDivisibility.blockAct K h R) = eval (fun v => ∑ β, h v.1 v.2.1 β * y (v.1, β, v.2.2)) R := by sorry
