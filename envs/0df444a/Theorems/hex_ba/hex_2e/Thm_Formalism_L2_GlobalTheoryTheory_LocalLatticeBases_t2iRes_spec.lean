-- Prove2me | Theorems.hex_ba.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_t2iRes_spec
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.t2iRes_spec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:00:18.168939+00:00
-- url     : https://prove2.me/theorems/ba2e1921-223a-5c90-84ae-f869899e0b09
-- title:
--   Local Lattice Bases: t2i Res spec
-- statement:
--   The Local Lattice Bases construction uses the t2i Res spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L240-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/PolynomialFunctionFrameTranslate.lean#L240-L242

import Definitions.hex_4e.hex_7a.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_MetricDisjointSupportOrthogonal
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_b2.hex_48.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionFamilyOf
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_dd.hex_00.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PolynomialFunctionFrameTranslate
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable {D : D7} {u : D.what₂.Word}
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.t2iRes_spec (Tf : FormsTied D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (x : ((D.fm u).lat 0).V) (c : (D.mem u).C.cls 0) :
    (D.fm u).emb 0 (t2iRes Tf hS x c) = fun c' => if c' = c then (D.fm u).emb 0 x c' else 0 := by sorry
