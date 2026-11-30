-- Prove2me | Theorems.hex_cb.hex_f3.Thm_GlobalTheory_CoefTorusWeight_weight_preserved
-- name    : GlobalTheory.CoefTorusWeight.weight_preserved
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T11:16:04.316916+00:00
-- url     : https://prove2.me/theorems/cbf37841-1795-4605-bdcd-af2ed3b119ad
-- title:
--   Coef Torus Weight: weight preserved
-- statement:
--   The Coef Torus Weight construction uses the weight preserved property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylTensorCoefSpaceEndomorphismPreservesTorusWei.lean#L53-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylTensorCoefSpaceEndomorphismPreservesTorusWei.lean#L53-L97

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_a0.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylTensorCoefSpaceEndomorphismPreservesTorusWei
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory GlobalTheory.CoefTorusWeight

theorem GlobalTheory.CoefTorusWeight.weight_preserved (K : Type) [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
    (lam : ι → DomWeight n) (g : Module.End K (VV K lam))
    (hg : ∀ (h : ι → GL (Fin n) K) v, g (rhoK lam h v) = rhoK lam h (g v)) (v : VV K lam)
    (hv : ∀ m ∈ (v : Pol K ι n).support, ∀ τ a, ∑ s : Fin n, m (τ, a, s) = (lam τ).natW a) :
    ∀ m ∈ ((g v : VV K lam) : Pol K ι n).support, ∀ τ a,
      ∑ s : Fin n, m (τ, a, s) = (lam τ).natW a := by sorry
