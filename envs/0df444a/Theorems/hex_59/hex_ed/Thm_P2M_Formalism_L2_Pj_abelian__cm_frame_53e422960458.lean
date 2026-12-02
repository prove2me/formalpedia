-- Prove2me | Theorems.hex_59.hex_ed.Thm_P2M_Formalism_L2_Pj_abelian__cm_frame_53e422960458
-- name    : P2M_Formalism_L2_Pj_abelian__cm_frame_53e422960458
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T11:07:01.322948+00:00
-- url     : https://prove2.me/theorems/59ed64f8-3833-5cd0-a343-b37dd9e442a5
-- title:
--   P2 M Formalism L2 Pj abelian  cm frame 53e422960458: P2 M Formalism L2 Pj abelian  cm frame 53e422960458
-- statement:
--   The P2 M Formalism L2 Pj abelian  cm frame 53e422960458 construction uses the P2 M Formalism L2 Pj abelian  cm frame 53e422960458 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkFD.lean#L52-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/RosatiLatticeNorms/LinkFD.lean#L52-L79

import Definitions.hex_fc.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_D6P4Statement
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_fc.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantConjugateTransfer
import Definitions.hex_93.hex_be.Def_Formalism_LocalToGlobal_ProjectiveLattices_EquivariantFiniteGroup
import Definitions.hex_33.hex_71.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LinkFD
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_Formalism_L2_Pj_abelian__cm_frame_53e422960458 (Xx : DataX E r) (la : Wt Xx.Ψ r) (P : Frame Xx.Ψ r → ℂ) (z0 : Frame Xx.Ψ r) (M w : ℝ)
    (hSS : P ∈ Xx.SS la) (hM : 0 < M) (hw : (∑ τ, Xx.spread la τ) ≤ w) (hw1 : 1 ≤ w) (hr : 0 < r)
    (htr : ∀ v ∈ Xx.L', herm Xx.Gm v v = 0 → ∀ b : E, cc b = b → IsIntegral ℤ b →
      ∃ γ ∈ Xx.Γ, Xx.χ la γ = 1 ∧
        ∀ τ : Xx.Ψ, (γ : Matrix (Fin r) (Fin r) E).map τ.1 = Xx.flowMat v τ ((M : ℂ) * τ.1 b))
    (hz0 : z0 ∈ Xx.dom) (hhalf : ∀ x ∈ Xx.dom, Xx.pnorm la P x ≤ 2 * Xx.pnorm la P z0)
    (hpos : 0 < Xx.pnorm la P z0) :
    ∃ (x : Frame Xx.Ψ r) (lam : Fin r → Fin r → E), x ∈ Xx.dom ∧
      LamBasis Xx (frameBasisRadius r Xx.p0 (fdeg E) (dE E) (Real.sqrt (epStar M (fdeg E) w Xx.k0))
        (3 * frameRadius w r / 5)) x lam ∧
      P x ≠ 0 ∧ ∀ τ v, Xx.maj x τ v ≤ 2 * Xx.maj z0 τ v := by sorry

alias «Formalism».«L2».«Pj».«abelian₂».«cm_frame» := P2M_Formalism_L2_Pj_abelian__cm_frame_53e422960458
