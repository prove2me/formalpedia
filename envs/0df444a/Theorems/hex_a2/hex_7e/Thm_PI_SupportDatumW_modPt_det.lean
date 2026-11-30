-- Prove2me | Theorems.hex_a2.hex_7e.Thm_PI_SupportDatumW_modPt_det
-- name    : PI.SupportDatumW.modPt_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:49:57.408211+00:00
-- url     : https://prove2.me/theorems/a27ee9d9-2bc7-57b4-b8af-b14abeec0978
-- title:
--   Support Datum W: mod Pt det
-- statement:
--   The Support Datum W construction uses the mod Pt det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/DeterminantFormIdentity.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SupportDatum/DeterminantFormIdentity.lean#L68-L88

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

theorem PI.SupportDatumW.modPt_det (D : Formalism.BasicNotions.D7) (δ : ∀ p : PlF D, (D.s.atP p).Fp) (T T' : ℕ) (p : PlF D)
    (w : Point D.host.E (D.R.rS + 1)) (a : Loc.Pt (D.s.atP p).Ep (D.R.rS + 1))
    (ha : modPt δ T T' p w = some a) :
    a.mat.det = blkDet (mapBlocks (blkTop δ T T' p) 1 w.1) := by sorry
