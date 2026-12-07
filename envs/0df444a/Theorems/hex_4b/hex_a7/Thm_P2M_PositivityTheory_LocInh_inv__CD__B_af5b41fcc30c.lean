-- Prove2me | Theorems.hex_4b.hex_a7.Thm_P2M_PositivityTheory_LocInh_inv__CD__B_af5b41fcc30c
-- name    : P2M_PositivityTheory_LocInh_inv__CD__B_af5b41fcc30c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:36:40.834828+00:00
-- url     : https://prove2.me/theorems/4ba78df7-5b8a-59f7-ad8c-771f1e50bff3
-- title:
--   P2 M Positivity Theory Loc Inh inv  CD  B af5b41fcc30c: P2 M Positivity Theory Loc Inh inv  CD  B af5b41fcc30c
-- statement:
--   The P2 M Positivity Theory Loc Inh inv  CD  B af5b41fcc30c construction uses the P2 M Positivity Theory Loc Inh inv  CD  B af5b41fcc30c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L104-L105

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

theorem P2M_PositivityTheory_LocInh_inv__CD__B_af5b41fcc30c (g : GQ l) (b : Per6.Bcris l) : ιCD l (Per6.σB g b) = Per6.σD g (ιCD l b) := by sorry

alias «PositivityTheory».«LocInh».«inv_ιCD_σB» := P2M_PositivityTheory_LocInh_inv__CD__B_af5b41fcc30c
