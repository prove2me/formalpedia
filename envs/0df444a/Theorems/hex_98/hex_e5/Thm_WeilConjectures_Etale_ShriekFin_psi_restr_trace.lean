-- Prove2me | Theorems.hex_98.hex_e5.Thm_WeilConjectures_Etale_ShriekFin_psi_restr_trace
-- name    : WeilConjectures.Etale.ShriekFin.psi_restr_trace
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:58.910492+00:00
-- url     : https://prove2.me/theorems/98e5a86d-f298-5b1a-bb78-4f89dfe40d87
-- title:
--   Triangle identity for the trace adjunction of a finite étale map, first form
-- statement:
--   For $\pi:Y\to X$ finite étale (universe $0$) and $G$ on $X_{ét}$, $\psi_{\pi^{*}G}$ followed by $\pi^{*}$ of the trace $\pi_*\pi^{*}G\to G$ is the identity of $\pi^{*}G$.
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

theorem WeilConjectures.Etale.ShriekFin.psi_restr_trace (G : SmallEtaleAbelianSheaf X) :
    (WeilConjectures.Etale.ShriekFin.psi π).app ((restr π).obj G) ≫ (restr π).map (TraceFormula.Finiteness.trace π G) = 𝟙 _ := by sorry
