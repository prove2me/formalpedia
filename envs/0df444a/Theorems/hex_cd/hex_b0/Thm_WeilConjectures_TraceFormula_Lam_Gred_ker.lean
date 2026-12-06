-- Prove2me | Theorems.hex_cd.hex_b0.Thm_WeilConjectures_TraceFormula_Lam_Gred_ker
-- name    : WeilConjectures.TraceFormula.Lam.Gred_ker
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T18:04:42.027657+00:00
-- url     : https://prove2.me/theorems/cdb0853f-0c52-5a3c-8062-f728b03ab6a6
-- title:
--   The kernel of the reduction of Godement terms from Z/l^(n+1) to Z/l^(j+1) is l^(j+1) times the terms
-- statement:
--   Let $X$ be a scheme, $\ell$ a prime and $j\le\nu$. In every degree $q$, the kernel of the map of Godement terms of global sections induced by the reduction $\mathbb Z/\ell^{\nu+1}\to\mathbb Z/\ell^{j+1}$ of constant sheaves on the small étale site of $X$ consists of the multiples of $\ell^{j+1}$.
-- source:
--   P. Deligne, SGA 4 1/2, Rapport sur la formule des traces, 4.12 (b) and (c): the cohomology complexes are replaced by complexes with flat components, compatible with extension of scalars, by means of the Godement resolution, pp. 97-98 (PDF pp. 102-103); SGA 4, tome 3 (reedition), Exposé XVII, 4.2.10. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_2b.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotient
import Definitions.hex_80.hex_57.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientColimits
import Definitions.hex_69.hex_ac.Def_WeilConjectures_CurveTrace_PerfectGodementQuotientExact
import Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
import Definitions.hex_5c.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementSectionsColimits
import Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
import Definitions.hex_8d.hex_ce.Def_WeilConjectures_CurveTrace_PerfectSectionsEvaluation
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_b1.hex_7e.Def_WeilConjectures_TraceFormula_CorollaryLamExact
import Definitions.hex_6b.hex_fd.Def_WeilConjectures_TraceFormula_CorollaryLamGodement
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.TraceFormula.Model

theorem WeilConjectures.TraceFormula.Lam.Gred_ker (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{0}) {j ν : ℕ} (h : j ≤ ν) (q : ℕ) (x : (GLz ℓ X ν).X q)
    (hx : Gred ℓ X h q x = 0) :
    ∃ y : (GLz ℓ X ν).X q, x = ((ℓ : ZMod (ℓ ^ (ν + 1))) ^ (j + 1)) • y := by sorry
