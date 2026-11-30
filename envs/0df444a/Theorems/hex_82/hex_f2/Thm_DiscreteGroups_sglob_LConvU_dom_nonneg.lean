-- Prove2me | Theorems.hex_82.hex_f2.Thm_DiscreteGroups_sglob_LConvU_dom_nonneg
-- name    : DiscreteGroups.sglob.LConvU.dom_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:16:44.46546+00:00
-- url     : https://prove2.me/theorems/82f25c83-141c-5d63-bffa-09c14cb8a3a7
-- title:
--   LConv U: dom nonneg
-- statement:
--   The LConv U construction uses the dom nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L146-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvUnifB.lean#L146-L211

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_70.hex_c8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifA
import Definitions.hex_6d.hex_ff.Def_GroundTheory_AutomorphicForms_JacquetAdmissible
import Definitions.hex_b8.hex_1e.Def_GroundTheory_AutomorphicForms_Cartan
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Definitions.hex_38.hex_5d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnifB
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvU
open GroundTheory.Automorphic GroundTheory.Automorphic.Cartan
  GroundTheory.Automorphic.Parabolic ValuativeRel Matrix

theorem DiscreteGroups.sglob.LConvU.dom_nonneg {n : ℕ} (P : (Fin n → ℤ) → Prop) (h0 : P 0) (hgen : ∀ i, P (gen n i))
    (hadd : ∀ μ ν, IsDominant μ → IsDominant ν → P μ → P ν → P (μ + ν)) :
    ∀ N : ℕ, ∀ μ : Fin n → ℤ, IsDominant μ → (∀ j, 0 ≤ μ j) → ∑ j, μ j ≤ N → P μ := by sorry
