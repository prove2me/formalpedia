-- Prove2me | Theorems.hex_65.hex_35.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_norm_form_smul_smul
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_form_smul_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:58:14.226638+00:00
-- url     : https://prove2.me/theorems/65352842-af47-5011-b94f-040a7c392c92
-- title:
--   Local Lattice Bases: norm form smul smul
-- statement:
--   The Local Lattice Bases construction uses the norm form smul smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L26-L29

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

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.norm_form_smul_smul (lam : ι → DomWeight n) (c : ℂ) (p : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    nfAll lam (c • p) (c • p) = (c * starRingEnd ℂ c) * nfAll lam p p := by sorry
