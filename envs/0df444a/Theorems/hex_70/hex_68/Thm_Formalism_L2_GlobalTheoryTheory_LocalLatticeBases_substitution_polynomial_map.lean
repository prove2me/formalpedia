-- Prove2me | Theorems.hex_70.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_substitution_polynomial_map
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_polynomial_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:09:14.017782+00:00
-- url     : https://prove2.me/theorems/70682260-6443-59d8-8faf-ac1992b97bbe
-- title:
--   Local Lattice Bases: substitution polynomial map
-- statement:
--   The Local Lattice Bases construction uses the substitution polynomial map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L50-L59

import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Forms NumberField Classical Formalism.UG IsDedekindDomain
variable {ι : Type} [Fintype ι] {n : ℕ}
variable {K : Type} [Field K]

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.substitution_polynomial_map (φ : K →+* ℂ) (M : ι → Matrix (Fin n) (Fin n) K) (P : MvPolynomial (ι × Fin n × Fin n) K) :
    MvPolynomial.map φ (t2iSub M P) = subP (fun τ => (M τ).map φ) (MvPolynomial.map φ P) := by sorry
