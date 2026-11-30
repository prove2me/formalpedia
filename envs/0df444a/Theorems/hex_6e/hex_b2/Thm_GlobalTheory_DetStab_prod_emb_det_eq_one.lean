-- Prove2me | Theorems.hex_6e.hex_b2.Thm_GlobalTheory_DetStab_prod_emb_det_eq_one
-- name    : GlobalTheory.DetStab.prod_emb_det_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:50:54.693007+00:00
-- url     : https://prove2.me/theorems/6eb2c2a1-15ab-52a6-9df5-31ab1f7a3dae
-- title:
--   Det Stab: prod emb det eq one
-- statement:
--   The Det Stab construction uses the prod emb det eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralDetOfStable.lean#L57-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralDetOfStable.lean#L57-L94

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_18.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralDetOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Ker GlobalTheory.RatEqui
open GlobalTheory GlobalTheory.DetStab

theorem GlobalTheory.DetStab.prod_emb_det_eq_one (D : D7) (χ : IdE D → ℂ) (hχ : IsChi D χ) (n : ℕ)
    (L : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (hL : SD D L) (γ : Matrix (Fin n) (Fin n) D.host.E)
    (hu : γ * adj D γ = 1) (hs : ∀ v, v ∈ L ↔ γ.mulVec v ∈ L) : ∏ τ, embT D τ γ.det = 1 := by sorry
