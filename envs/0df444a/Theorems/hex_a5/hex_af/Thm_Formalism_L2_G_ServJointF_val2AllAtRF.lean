-- Prove2me | Theorems.hex_a5.hex_af.Thm_Formalism_L2_G_ServJointF_val2AllAtRF
-- name    : Formalism.L2.G.ServJointF.val2AllAtRF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:03.920157+00:00
-- url     : https://prove2.me/theorems/a5af1aed-1369-5fbb-a6d0-0dab71f1ddea
-- title:
--   Serv Joint F: val2 All At RF
-- statement:
--   The Serv Joint F construction uses the val2 All At RF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L84-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ServJointF.lean#L84-L102

import Definitions.hex_e5.hex_36.Def_Formalism_LocalToGlobal_GroupLattices_JointServices_ValIntNonneg
import Definitions.hex_fb.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ServJointF
import Theorems.hex_e4.hex_18.Thm_Formalism_L2_G_ServJoint_VGeq_vw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.L2.DIV Formalism.L2.Indef
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServJointF
open Formalism.L2.G.ServJoint

theorem Formalism.L2.G.ServJointF.val2AllAtRF (D : D7) (L : SizeData₂ D) (B : ColBrF D) (hB : B.Tied) (hcut : ∀ μ, DV.Used D μ → CutUp D μ)
    (h : Formalism.MainNotions.LocalQuadraticParts.adm2 D L) (u : D.what₂.Word) (Nu : Submodule (𝓞 D.what₂.LL) (Fin (B.Dc.a (B.wU u)) → D.what₂.LL))
    (hNu : ∀ x ∈ Nu, B.eNu u x ∈ L.NuLat u) (z : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    ∀ φ ∈ Nu, ∀ F ∈ B.Df1.Mt (B.tz z),
      B.Dc.Pt (B.wU u) (B.tz z) φ F = 0 ∨
        ((⌊ur D (D.plEq.symm z) (L.sg u (D.plEq.symm z))⌋ : ℤ) : ℝ) ≤ (Formalism.DivisionValues.vw z (B.Dc.Pt (B.wU u) (B.tz z) φ F) : ℝ) := by sorry
