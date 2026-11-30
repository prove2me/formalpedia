-- Prove2me | Theorems.hex_bc.hex_35.Thm_Formalism_L2_SG_Pf_ProdEApprox_mem_ballS
-- name    : Formalism.L2.SG.Pf.ProdEApprox.mem_ballS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:55:08.836258+00:00
-- url     : https://prove2.me/theorems/bc354463-bcf7-5b6e-bc5f-edc108ad37b8
-- title:
--   Prod EApprox: mem ball S
-- statement:
--   The Prod EApprox construction uses the mem ball S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxAd.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ProdEApproxAd.lean#L28-L30

import Mathlib
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox
import Definitions.hex_98.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_DedekindLFunctions
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {K : Type*} [Field K] [ValuativeRel K]

theorem Formalism.L2.SG.Pf.ProdEApprox.mem_ballS {c x : K} : x ∈ ballS c ↔ valuation K x ≤ valuation K c := by sorry
