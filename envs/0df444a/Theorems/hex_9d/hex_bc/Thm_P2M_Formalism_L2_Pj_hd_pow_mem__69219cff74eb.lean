-- Prove2me | Theorems.hex_9d.hex_bc.Thm_P2M_Formalism_L2_Pj_hd_pow_mem__69219cff74eb
-- name    : P2M_Formalism_L2_Pj_hd_pow_mem__69219cff74eb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:56:29.986257+00:00
-- url     : https://prove2.me/theorems/9dbc989b-3aa9-5820-9c08-798b519aa20f
-- title:
--   P2 M Formalism L2 Pj hd pow mem  69219cff74eb: P2 M Formalism L2 Pj hd pow mem  69219cff74eb
-- statement:
--   The P2 M Formalism L2 Pj hd pow mem  69219cff74eb construction uses the P2 M Formalism L2 Pj hd pow mem  69219cff74eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L90-L108

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_31.hex_6e.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftRG
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {Λ : Type*} [CommRing Λ] {σ : Type*} [DecidableEq σ] (hd : (σ →₀ ℕ) → Λ →+ Λ)
variable {hd}

theorem P2M_Formalism_L2_Pj_hd_pow_mem__69219cff74eb (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (I : Ideal Λ) (n : ℕ) {z : Λ}
    (hz : z ∈ I ^ n) (β : σ →₀ ℕ) : hd β z ∈ I ^ (n - Finsupp.degree β) := by sorry

alias «Formalism».«L2».«Pj».«hd_pow_mem'» := P2M_Formalism_L2_Pj_hd_pow_mem__69219cff74eb
