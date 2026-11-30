-- Prove2me | Theorems.hex_b0.hex_08.Thm_Formalism_L2_Pj_LPb_JK_mul
-- name    : Formalism.L2.Pj.LPb.JK_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:29.092289+00:00
-- url     : https://prove2.me/theorems/b008f8c2-b69d-5ddd-91a5-384d294d9cd2
-- title:
--   LPb: JK mul
-- statement:
--   The LPb construction uses the JK mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L72-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LevelPb.lean#L72-L110

import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_d3.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_LevelPb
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
open NumberField IsDedekindDomain Formalism.BasicNotions Polynomial ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped Pointwise
open Formalism.L2.Pj.LPb
variable (D : D7)

theorem Formalism.L2.Pj.LPb.JK_mul (p : ℕ) (e : ℤ) (hp : (p : ℤ) ∣ e ^ 2 - e + mE D) (hc : IsCoprime (1 - 2 * e) (p : ℤ)) :
    JK D p e * JK D p (1 - e) = Ideal.span {(p : 𝓞 D.host.K)} := by sorry
