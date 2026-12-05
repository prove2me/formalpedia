-- Prove2me | Theorems.hex_c0.hex_21.Thm_WeilConjectures_P1Proper_TorsorClass_torsorClassHyp
-- name    : WeilConjectures.P1Proper.TorsorClass.torsorClassHyp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:19.162529+00:00
-- url     : https://prove2.me/theorems/c0214bcc-6d4a-5dad-8931-cc92c564ec37
-- title:
--   $H^1$ is classified by finite étale torsors
-- statement:
--   For every finite abelian group $M$, `TorsorClassHyp M` holds: there is, for every scheme $X$, a map from finite étale $M$-torsors over $X$ to $H^1(X_{\mathrm{et}},M)$ which is surjective, sends a torsor to $0$ exactly when it has a section, and is compatible with base change (a cartesian, $M$-equivariant map of torsors over $g:Y\to X$ sends classes to their pullbacks).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ), p. 4. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale
open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.LocConstU WeilConjectures.P1Proper.FFaith
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {M : Ab.{u + 1}} [Finite M]

theorem WeilConjectures.P1Proper.TorsorClass.torsorClassHyp (M : Ab.{u + 1}) [Finite M] : TorsorClassHyp M := by sorry
