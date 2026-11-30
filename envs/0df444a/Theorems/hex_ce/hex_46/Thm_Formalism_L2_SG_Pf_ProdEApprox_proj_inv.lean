-- Prove2me | Theorems.hex_ce.hex_46.Thm_Formalism_L2_SG_Pf_ProdEApprox_proj_inv
-- name    : Formalism.L2.SG.Pf.ProdEApprox.proj_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:15:52.114244+00:00
-- url     : https://prove2.me/theorems/ce461b0f-1447-4b03-8d30-ef7c62d8e6b1
-- title:
--   Prod EApprox: proj inv
-- statement:
--   The Prod EApprox construction uses the proj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxClose.lean#L21-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxClose.lean#L21-L62

import Mathlib
import Definitions.hex_42.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxLoc
import Definitions.hex_eb.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {A : Type*} [CommRing A] {n : ℕ}

theorem Formalism.L2.SG.Pf.ProdEApprox.proj_inv (f : Fin n → ℕ) (hf : ∀ i, f i < n) {J : AddSubgroup A} (hJ : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J)
    (e : A) (he : e * e = e) (x : GL (Fin n) A)
    (hlow : ∀ i j, f i ≤ f j → ((x : Matrix (Fin n) (Fin n) A) - 1) i j = 0)
    (hx : EntIn J (e • ((x : Matrix (Fin n) (Fin n) A) - 1))) :
    EntIn J (e • (((x⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) - 1)) := by sorry
