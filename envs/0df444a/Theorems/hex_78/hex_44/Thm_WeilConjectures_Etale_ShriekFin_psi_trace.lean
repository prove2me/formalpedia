-- Prove2me | Theorems.hex_78.hex_44.Thm_WeilConjectures_Etale_ShriekFin_psi_trace
-- name    : WeilConjectures.Etale.ShriekFin.psi_trace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:38.700479+00:00
-- url     : https://prove2.me/theorems/78448ddd-7977-5860-8105-c64ed44acc96
-- title:
--   Triangle identity for the trace adjunction of a finite étale map, second form
-- statement:
--   For $\pi:Y\to X$ finite étale (universe $0$) and $F$ on $Y_{ét}$, $\pi_*\psi_F$ followed by the trace $\pi_*\pi^{*}\pi_*F\to\pi_*F$ is the identity of $\pi_*F$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShriekFin
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

theorem WeilConjectures.Etale.ShriekFin.psi_trace (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePushforward π).map ((WeilConjectures.Etale.ShriekFin.psi π).app F) ≫
      TraceFormula.Finiteness.trace π ((smallEtalePushforward π).obj F) = 𝟙 _ := by sorry
