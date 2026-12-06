-- Prove2me | Theorems.hex_5b.hex_f0.Thm_WeilConjectures_CurveTrace_Godement_Normalized_injectiveComparison_sections_quasiIso
-- name    : WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison_sections_quasiIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T14:54:19.422784+00:00
-- url     : https://prove2.me/theorems/5bf0a7a6-9d12-53ed-b979-4a1fe0b77c79
-- title:
--   The Godement-to-injective comparison becomes a quasi-isomorphism after global sections
-- statement:
--   Let $X$ be a scheme and $A$ an abelian sheaf on the small étale site of $X$. The comparison map from the normalized Godement resolution of $A$ to the chosen injective resolution of $A$ becomes a quasi-isomorphism after applying the global sections functor termwise.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution); The Stacks Project, Derived Categories, Lemma 13.16.7 (Leray's acyclicity lemma, Tag 015E). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
import Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement.Normalized
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison_sections_quasiIso (X : Scheme.{0}) (A : SmallEtaleAbelianSheaf X) :
    QuasiIso
      ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (injectiveComparison X A)) := by sorry
