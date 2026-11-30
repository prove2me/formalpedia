-- Prove2me | Theorems.hex_a2.hex_ce.Thm_PI_SupportDatumW_blkDet_map
-- name    : PI.SupportDatumW.blkDet_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:52:30.950693+00:00
-- url     : https://prove2.me/theorems/a2ce4363-c620-5ac5-ae56-82a2987b5bef
-- title:
--   Support Datum W: blk Det map
-- statement:
--   The Support Datum W construction uses the blk Det map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/DeterminantFormIdentity.lean#L49-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/DeterminantFormIdentity.lean#L49-L61

import Mathlib
import Definitions.hex_aa.hex_e4.Def_Formalism_PeriodIntegrals_SupportParts
import Definitions.hex_36.hex_d5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_Blocks
import Definitions.hex_30.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_PowModTwoOfSq
import Definitions.hex_8b.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_ModKUnitMul
import Definitions.hex_0b.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SupportDatum_DeterminantFormIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SupportDatumW
open NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators ComplexOrder
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.SupportDatumW.blkDet_map (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D)
    (bs : List (D.host.E × ℕ)) (a : ℕ) (h : ∀ b ∈ bs, b.1 ≠ 0) :
    blkDet (mapBlocks (blkTop δ T T' p) a bs) =
      (D.s.atP p).ιE (blkDet bs) * prodFac (gF D δ T T' p) a bs := by sorry
