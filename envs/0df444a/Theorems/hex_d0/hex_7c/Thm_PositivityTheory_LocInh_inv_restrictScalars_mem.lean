-- Prove2me | Theorems.hex_d0.hex_7c.Thm_PositivityTheory_LocInh_inv_restrictScalars_mem
-- name    : PositivityTheory.LocInh.inv_restrictScalars_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:28.196748+00:00
-- url     : https://prove2.me/theorems/d07c4af9-11a8-5dca-82bc-a9cf8e58dfeb
-- title:
--   Loc Inh: inv restrict Scalars mem
-- statement:
--   The Loc Inh construction uses the inv restrict Scalars mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L87-L89

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem PositivityTheory.LocInh.inv_restrictScalars_mem (K : FinExt l) (σ : Gal(PadicAlgCl l/K.1)) :
    σ.restrictScalars ℚ_[l] ∈ GK K := by sorry
