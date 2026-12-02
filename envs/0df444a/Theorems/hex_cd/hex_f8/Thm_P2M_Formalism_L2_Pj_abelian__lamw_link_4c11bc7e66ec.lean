-- Prove2me | Theorems.hex_cd.hex_f8.Thm_P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec
-- name    : P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:16:54.79564+00:00
-- url     : https://prove2.me/theorems/cdf86ced-560f-5cde-a8d8-3aff5b7631df
-- title:
--   P2 M Formalism L2 Pj abelian  lamw link 4c11bc7e66ec: P2 M Formalism L2 Pj abelian  lamw link 4c11bc7e66ec
-- statement:
--   The P2 M Formalism L2 Pj abelian  lamw link 4c11bc7e66ec construction uses the P2 M Formalism L2 Pj abelian  lamw link 4c11bc7e66ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L66-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/CmFrameOfEq.lean#L66-L137

import Definitions.hex_d0.hex_99.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamPtClauses
import Definitions.hex_2c.hex_62.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkNum
import Definitions.hex_ba.hex_11.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_LambdaLowerBound
import Definitions.hex_9f.hex_5e.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_CmFrameOfEq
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

theorem P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec (T : Formalism.L2.Pj.Core D) (h : LawsCore T) (large₂ : SizeData₂ D) (j : ℕ) (hj : InR D j)
    (w : WeightFamilies.Wt D j) (C A : ℝ) (hM5 : SiegelSpaceAlgebra (E := D.host.E)) (hKey : KeyCore)
    (hLH : ReciprocityTheory.MultiplicativeHeights.LemmaHStatement)
    (Xx : (T.U j T.σ₀).Comp → DataX D.host.E D.R.r) (hX : ∀ k, (Xx k).toData = (T.U j T.σ₀).X k)
    (M wf : ℝ) (hM : 0 < M)
    (hwf : ∀ k, (∑ τ, ((T.U j T.σ₀).X k).spread (laU (T.U j T.σ₀) (wtA w) w.n k) τ) ≤ wf) (hwf1 : 1 ≤ wf)
    (hr : 0 < D.R.r)
    (htr : ∀ k, ∀ v ∈ (Xx k).L', herm ((T.U j T.σ₀).X k).Gm v v = 0 → ∀ b : D.host.E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ ((T.U j T.σ₀).X k).Γ, ((T.U j T.σ₀).X k).χ (laU (T.U j T.σ₀) (wtA w) w.n k) γ = 1 ∧
        ∀ τ : ((T.U j T.σ₀).X k).Ψ, (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E).map τ.1 =
          ((T.U j T.σ₀).X k).flowMat v τ ((M : ℂ) * τ.1 b))
    (hAA : ∀ k, ∀ a ∈ D.host.AA, ∀ v ∈ (Xx k).L', a • v ∈ (Xx k).Λ)
    (aMax : ℕ) (hPt : ∀ La, LamPtSt T j La) (hDeg : LamDegSt T.Q.H large₂.logOm) (hInd : LamIndSt)
    (hTie : ∀ k, LamTieSt T h j w (laOf Xx M wf k) aMax) (hLa1 : ∀ k, 1 ≤ laOf Xx M wf k)
    (hroom : ∀ k, ∀ s : ℕ, s ≤ aMax →
      (pDeg large₂.logOm + (1 / 2) * Real.log (laOf Xx M wf k)) *
          ((s : ℝ) + ((D.R.f * ((T.Q.Dw j).p + (T.Q.Dw j).q) : ℕ) : ℝ) * w.n) +
        (s : ℝ) * Real.log ((D.R.r : ℝ) * laOf Xx M wf k) ≤
      WeightFamilies.PP0v D large₂ C A * (1 + Real.log w.size) * w.size) :
    Formalism.MainNotions.Gaps.EtaleWeightGaps.LAMwAt large₂ (recB h) j w C A := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«lamw_link» := P2M_Formalism_L2_Pj_abelian__lamw_link_4c11bc7e66ec
