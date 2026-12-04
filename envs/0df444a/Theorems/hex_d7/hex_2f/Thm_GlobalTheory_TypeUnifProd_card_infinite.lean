-- Prove2me | Theorems.hex_d7.hex_2f.Thm_GlobalTheory_TypeUnifProd_card_infinite
-- name    : GlobalTheory.TypeUnifProd.card_infinite
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:36.562989+00:00
-- url     : https://prove2.me/theorems/d72f6510-65b9-59e3-8986-145727f54ae8
-- title:
--   Type Unif Prod: card infinite
-- statement:
--   The Type Unif Prod construction uses the card infinite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VENatEqZero.lean#L100-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VENatEqZero.lean#L100-L109

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_a8.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexMulMeasure
import Definitions.hex_e2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdResQZpow
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VENatEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.HL
open GlobalTheory GlobalTheory.TypeUnifProd
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TypeUnifProd.card_infinite (D : D7) :
    Fintype.card (InfinitePlace D.host.E) = Module.finrank ℚ D.host.F := by sorry
