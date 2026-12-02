-- Prove2me | Theorems.hex_5a.hex_c6.Thm_P2M_Formalism_L2_Pj_abelian__cm_frame_of_eq_3cc08bd6d44f
-- name    : P2M_Formalism_L2_Pj_abelian__cm_frame_of_eq_3cc08bd6d44f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:16:59.908821+00:00
-- url     : https://prove2.me/theorems/5ac64bc7-8b99-5d45-8664-6557c13a98f2
-- title:
--   P2 M Formalism L2 Pj abelian  cm frame of eq 3cc08bd6d44f: P2 M Formalism L2 Pj abelian  cm frame of eq 3cc08bd6d44f
-- statement:
--   The P2 M Formalism L2 Pj abelian  cm frame of eq 3cc08bd6d44f construction uses the P2 M Formalism L2 Pj abelian  cm frame of eq 3cc08bd6d44f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L15-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L15-L29

import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.abelian₂
open CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj Formalism.MainNotions Formalism.BasicNotions Formalism.L2.LamCM ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {D : D7}

theorem P2M_Formalism_L2_Pj_abelian__cm_frame_of_eq_3cc08bd6d44f {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (Xx : DataX E r) (Y : Data E r)
    (hX : Xx.toData = Y) (la : Wt Y.Ψ r) (P : Frame Y.Ψ r → ℂ) (z0 : Frame Y.Ψ r) (M w : ℝ)
    (hSS : P ∈ Y.SS la) (hM : 0 < M) (hw : (∑ τ, Y.spread la τ) ≤ w) (hw1 : 1 ≤ w) (hr : 0 < r)
    (htr : ∀ v ∈ Xx.L', herm Y.Gm v v = 0 → ∀ b : E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ Y.Γ, Y.χ la γ = 1 ∧
        ∀ τ : Y.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = Y.flowMat v τ ((M : ℂ) * τ.1 b))
    (hz0 : z0 ∈ Y.dom) (hhalf : ∀ x ∈ Y.dom, Y.pnorm la P x ≤ 2 * Y.pnorm la P z0)
    (hpos : 0 < Y.pnorm la P z0) :
    ∃ (x : Frame Y.Ψ r) (lam : Fin r → Fin r → E), x ∈ Y.dom ∧
      LamBasis Xx (frameBasisRadius r Xx.p0 (fdeg E) (dE E) (Real.sqrt (epStar M (fdeg E) w Xx.k0))
        (3 * frameRadius w r / 5)) (hX ▸ x) lam ∧
      P x ≠ 0 := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«cm_frame_of_eq» := P2M_Formalism_L2_Pj_abelian__cm_frame_of_eq_3cc08bd6d44f
