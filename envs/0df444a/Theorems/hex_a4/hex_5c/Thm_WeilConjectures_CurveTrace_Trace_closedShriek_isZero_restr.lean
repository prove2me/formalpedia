-- Prove2me | Theorems.hex_a4.hex_5c.Thm_WeilConjectures_CurveTrace_Trace_closedShriek_isZero_restr
-- name    : WeilConjectures.CurveTrace.Trace.closedShriek_isZero_restr
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:11.33224+00:00
-- url     : https://prove2.me/theorems/a45c7263-0ecc-5d4a-96c8-f817970833d2
-- title:
--   Extension by zero of a closed pushforward vanishes off the closed part
-- statement:
--   Let $\bar X\supseteq\bar U$ be an open immersion $\iota$, $i_b:\bar Z\to\bar X$ a closed immersion, $i_p:Z_h\to\bar U$ a closed immersion and $\iota_Z:Z_h\to\bar Z$ an open immersion forming a cartesian square (universe $0$). For $M$ on $Z_h$, the restriction of $\iota_!i_{p*}M$ to the open complement of $\bar Z$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision

open WeilConjectures
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
include ιZ S1

theorem WeilConjectures.CurveTrace.Trace.closedShriek_isZero_restr (M : SmallEtaleAbelianSheaf Zh) :
    IsZero ((restr (jCompl ib)).obj ((shriek ι).obj ((smallEtalePushforward ip).obj M))) := by sorry
