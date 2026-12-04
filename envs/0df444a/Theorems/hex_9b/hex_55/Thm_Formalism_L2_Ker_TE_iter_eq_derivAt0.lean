-- Prove2me | Theorems.hex_9b.hex_55.Thm_Formalism_L2_Ker_TE_iter_eq_derivAt0
-- name    : Formalism.L2.Ker.TE.iter_eq_derivAt0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:21:40.004275+00:00
-- url     : https://prove2.me/theorems/9b55d47a-f601-50a4-b322-fa77efaa188e
-- title:
--   TE: iter eq deriv At0
-- statement:
--   The TE construction uses the iter eq deriv At0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L45-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThetaLocalEquivalence/AtZeroCompProdX.lean#L45-L58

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
open Classical

theorem Formalism.L2.Ker.TE.iter_eq_derivAt0 (G : VCx ι a b → ℂ) (hG : ContDiff ℂ ⊤ G) (m : DVar ι a b →₀ ℕ) (k : ℕ) (hk : k = Multiset.card m.toMultiset)
    (r : Fin k → DVar ι a b) (hr : ∀ i, (Finset.univ.filter fun j => r j = i).card = m i) :
    iteratedFDeriv ℂ k G 0 (fun j => coordX (r j)) = derivAt0 G m := by sorry
