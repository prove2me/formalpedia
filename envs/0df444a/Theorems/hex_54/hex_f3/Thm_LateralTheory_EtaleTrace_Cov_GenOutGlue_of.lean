-- Prove2me | Theorems.hex_54.hex_f3.Thm_LateralTheory_EtaleTrace_Cov_GenOutGlue_of
-- name    : LateralTheory.EtaleTrace.Cov.GenOutGlue_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:42.02396+00:00
-- url     : https://prove2.me/theorems/54f3ef30-eb25-598d-af51-832cf68247eb
-- title:
--   Cov: Gen Out Glue of
-- statement:
--   The Cov construction uses the Gen Out Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutGluePf.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutGluePf.lean#L17-L36

import Definitions.hex_19.hex_06.Def_Development_EtaleCohomology_EtaleTrace_GenOutPf
import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.GenOutGlue_of (h1 : GenOnAgree) (h2 : GenOnGen) : GenOutGlue := by sorry
