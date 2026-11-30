-- Prove2me | Theorems.hex_61.hex_3d.Thm_Formalism_L2_Pj_QAt_qbridge_of
-- name    : Formalism.L2.Pj.QAt.qbridge_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:36:26.824403+00:00
-- url     : https://prove2.me/theorems/613deeb5-08a5-54d5-9d42-196e2f77a20b
-- title:
--   QAt: qbridge of
-- statement:
--   The QAt construction uses the qbridge of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/ArcLineFunctions/QbridgeOf.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/ArcLineFunctions/QbridgeOf.lean#L56-L66

import Definitions.hex_b1.hex_a7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_ArcDatumIsArcPointBasis
import Definitions.hex_75.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcLineFunctions_QbridgeOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open scoped TensorProduct
variable {D : D7} {T : Core D}
attribute [instance] QDataAt.fK QDataAt.nfK QDataAt.alg
variable {h : LawsCore T} {j : ℕ} {ka : WeightFamilies.Wt D j} {CR Tt cc : ℝ}

theorem Formalism.L2.Pj.QAt.qbridge_of (large₂ : SizeData₂ D) (Ch Ah Cc Ac : ℝ) (q : QDataAt h j ka CR Tt cc)
    (be : HeightOneSpectrum (𝓞 T.Q.c.F) → ℝ)
    (s : Fin (WeightFamilies.rhoP (recB h) CR Tt cc j ka) → HeightOneSpectrum (𝓞 q.K₁) → ℝ)
    (a : Fin (WeightFamilies.rhoP (recB h) CR Tt cc j ka) → InfinitePlace q.K₁ → ℝ) (Carch Bdeg : ℝ)
    (hK : KerAt q) (hF : FinAt q large₂ Cc Ac be s) (hA : ArchAtQ q a Carch) (hD : DegAt q s a Bdeg)
    (hconj : ∀ τ F, (recB h).supN j ka ((starRingEnd ℂ).comp τ) F = (recB h).supN j ka τ F)
    (hroom : WeightFamilies.PPv D large₂ Ch Ah * ka.size + Carch + Bdeg +
        Real.log (WeightFamilies.rhoP (recB h) CR Tt cc j ka : ℝ) / 2 ≤ WeightFamilies.PPv D large₂ Cc Ac * ka.size) :
    QBridgeAt large₂ (recB h) j ka CR Ch Ah Cc Ac Tt cc := by sorry
