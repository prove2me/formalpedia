-- Prove2me | Theorems.hex_6d.hex_4b.Thm_Formalism_L2_Ker_TE_perm_of_cnt
-- name    : Formalism.L2.Ker.TE.perm_of_cnt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:41.633879+00:00
-- url     : https://prove2.me/theorems/6d4b4929-158f-5b1b-880e-5fef18edf36e
-- title:
--   TE: perm of cnt
-- statement:
--   The TE construction uses the perm of cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L17-L24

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
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.TE.perm_of_cnt {κ : Type} [DecidableEq κ] {k : ℕ} (f l : Fin k → κ)
    (h : ∀ i, (Finset.univ.filter fun j => f j = i).card = (Finset.univ.filter fun j => l j = i).card) :
    ∃ σ : Equiv.Perm (Fin k), f = l ∘ σ := by sorry
