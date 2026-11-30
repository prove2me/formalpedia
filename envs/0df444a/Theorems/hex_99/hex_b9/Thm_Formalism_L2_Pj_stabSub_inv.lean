-- Prove2me | Theorems.hex_99.hex_b9.Thm_Formalism_L2_Pj_stabSub_inv
-- name    : Formalism.L2.Pj.stabSub_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:30:48.670146+00:00
-- url     : https://prove2.me/theorems/99b9654b-998e-5a76-953c-fdfcbdc43aa8
-- title:
--   Pj: stab Sub inv
-- statement:
--   The Pj construction uses the stab Sub inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L219-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LiftRG.lean#L219-L277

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

theorem Formalism.L2.Pj.stabSub_inv (hd0 : ∀ x, hd 0 x = x)
    (hdm : ∀ β x z, hd β (x * z) = ∑ q ∈ antidiagonal β, hd q.1 x * hd q.2 z) (M : Subring Λ) {u : Λ}
    (hu : IsUnit u) (hs : u ∈ stabSub hd0 hdm M) (hM : (↑hu.unit⁻¹ : Λ) ∈ M) :
    (↑hu.unit⁻¹ : Λ) ∈ stabSub hd0 hdm M := by sorry
