-- Prove2me | Theorems.hex_90.hex_33.Thm_Formalism_L2_Ker_TE_map_blockAct
-- name    : Formalism.L2.Ker.TE.map_blockAct
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:09:43.897256+00:00
-- url     : https://prove2.me/theorems/90333b29-9495-53b5-99f1-d8b32f971e12
-- title:
--   TE: map block Act
-- statement:
--   The TE construction uses the map block Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L144-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L144-L152

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
import Definitions.hex_b0.hex_cf.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThetaLocalEquivalence_AtZeroCompProdX
import Theorems.hex_3c.hex_66.Thm_Formalism_L2_Col_map_blockAct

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

theorem Formalism.L2.Ker.TE.map_blockAct {L : Type} [Field L] (σ : K →+* L) {n : ℕ} (h : ι → Matrix (Fin n) (Fin n) K) (R : Pol K ι n) :
    MvPolynomial.map σ (Formalism.GradedWeylDivisibility.blockAct K h R) = Formalism.GradedWeylDivisibility.blockAct L (fun τ => (h τ).map σ) (MvPolynomial.map σ R) := by sorry
