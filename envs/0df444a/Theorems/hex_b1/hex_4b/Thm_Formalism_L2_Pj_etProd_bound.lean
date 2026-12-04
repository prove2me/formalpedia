-- Prove2me | Theorems.hex_b1.hex_4b.Thm_Formalism_L2_Pj_etProd_bound
-- name    : Formalism.L2.Pj.etProd_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:08:46.201283+00:00
-- url     : https://prove2.me/theorems/b14bc9a2-5a8e-559c-8def-c6508abc3f62
-- title:
--   Pj: et Prod bound
-- statement:
--   The Pj construction uses the et Prod bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EtArchPf.lean#L77-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/EtArchPf.lean#L77-L158

import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArch
import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_bd.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtDataPf
import Definitions.hex_67.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtPf
import Definitions.hex_8b.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_EtArchPf
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem Formalism.L2.Pj.etProd_bound (X : PT E) {DF : ℕ} (P : ReciprocityTheory.ChartRestriction.G.I2.Par X DF) (r1 : ℕ) (hr1 : 2 ≤ r1)
    (s : (Fin 1 → Vsp X.dim) → ℂ) (hs : s ∈ X.Sec 1 1) (hs0 : s ≠ 0) {i nt Nc : ℕ} {tableLineDegreeTwo : ℝ}
    (c : Fin (2 * r1 ^ 4 * i) → Fin nt → ℤ) (a : Fin (2 * r1 ^ 4 * i) → Fin nt → Fin X.r → Vsp X.dim)
    (hc : ∀ g t, |c g t| ≤ Nc) (ha : ∀ g t, TrOK X r1 (a g t)) (hnum : EtNum E X.r P.q P.m r1 Nc nt tableLineDegreeTwo) :
    ∏ g, ∑ t, |(c g t : ℝ)| * thRat X s (a g t) ≤ Real.exp (-(i : ℝ) * (P.ph - tableLineDegreeTwo)) := by sorry
