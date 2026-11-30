-- Prove2me | Theorems.hex_4c.hex_54.Thm_LateralTheory_EtaleTrace_Cov_genOnGen
-- name    : LateralTheory.EtaleTrace.Cov.genOnGen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:37:33.699362+00:00
-- url     : https://prove2.me/theorems/4c54735a-546f-5ec8-90d3-ad516cbd7d6a
-- title:
--   Cov: gen On Gen
-- statement:
--   The Cov construction uses the gen On Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutGluePf.lean#L38-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutGluePf.lean#L38-L53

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

theorem LateralTheory.EtaleTrace.Cov.genOnGen : GenOnGen := by sorry
