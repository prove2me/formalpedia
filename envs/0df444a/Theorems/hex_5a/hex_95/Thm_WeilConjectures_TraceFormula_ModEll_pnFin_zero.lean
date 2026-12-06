-- Prove2me | Theorems.hex_5a.hex_95.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_zero
-- name    : WeilConjectures.TraceFormula.ModEll.pnFin_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:16.509878+00:00
-- url     : https://prove2.me/theorems/5a95307c-e265-5417-8006-7c5437ee9917
-- title:
--   Finiteness of étale cohomology of constructible sheaves on zero-dimensional projective space
-- statement:
--   Assume `RadicialPushforwardHyp` (pushforward along a finite radicial morphism preserves constructibility). Let $\Omega$ be an algebraically closed field and $G$ a constructible torsion abelian sheaf on the small étale site of $\mathbb P^0_\Omega$. Then $H^i(\mathbb P^0_\Omega,G)$ is finite for every $i\ge 0$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.2; The Stacks Project, Étale Cohomology, Proposition 59.54.2 (Tag 03QC). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_68.hex_08.Def_WeilConjectures_CurveTrace_PerfectFiniteSupportHeavy3
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

theorem WeilConjectures.TraceFormula.ModEll.pnFin_zero (hrad : RadicialPushforwardHyp.{0}) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (G : SmallEtaleAbelianSheaf (PS Ω 0)) (hG : IsConstructibleTorsion G)
    (i : ℕ) : Finite (G.H i) := by sorry
