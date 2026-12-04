-- Prove2me | Theorems.hex_77.hex_f2.Thm_Formalism_L2_Ker_TE_blockAct_frDet
-- name    : Formalism.L2.Ker.TE.blockAct_frDet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:34:40.660072+00:00
-- url     : https://prove2.me/theorems/77f2f5a1-a922-53f9-8b09-9f08b719cdf4
-- title:
--   TE: block Act fr Det
-- statement:
--   The TE construction uses the block Act fr Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L154-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L154-L160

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

theorem Formalism.L2.Ker.TE.blockAct_frDet (g : ι → Matrix (Fin a) (Fin a) K) (τ : ι) :
    Formalism.GradedWeylDivisibility.blockAct K g (frDet K a τ) = C (g τ).det * frDet K a τ := by sorry
