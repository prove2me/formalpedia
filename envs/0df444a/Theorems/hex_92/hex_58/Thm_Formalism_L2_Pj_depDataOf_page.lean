-- Prove2me | Theorems.hex_92.hex_58.Thm_Formalism_L2_Pj_depDataOf_page
-- name    : Formalism.L2.Pj.depDataOf_page
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:44:33.500821+00:00
-- url     : https://prove2.me/theorems/9258b0b9-53a4-59fd-bac7-2ef5110fde28
-- title:
--   Pj: dep Data Of page
-- statement:
--   The Pj construction uses the dep Data Of page property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L245-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/DepthTie.lean#L245-L248

import Definitions.hex_20.hex_9e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspidalL2Subspace
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_7c.hex_83.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthPins
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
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
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions
variable {D : D7}
variable (T : Core D) (EX : ErrX D) (Tn : ℕ+) (vd : ℕ → ℝ) (aL aF : ℕ → (D.host.E →+* ℂ) × ℕ → ℕ) (nW Dp Dm : ℕ → ℕ)

theorem Formalism.L2.Pj.depDataOf_page : (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.g1 = D.host.g 0 ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.g2 = D.host.g 1 ∧ (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.q1 = D.host.q ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.dd = D.host.d ∧ (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.f = D.R.f ∧
    (depDataOf T EX Tn vd aL aF nW Dp Dm).Q.r = D.R.r := by sorry
