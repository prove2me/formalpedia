-- Prove2me | Theorems.hex_4d.hex_f5.Thm_CrystallineSemistableComparison_R_mk_mem_jacobson
-- name    : CrystallineSemistableComparison.R.mk_mem_jacobson
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:32:01.154758+00:00
-- url     : https://prove2.me/theorems/4df57250-5142-5de8-bef9-ee4e44257b2a
-- title:
--   R: mk mem jacobson
-- statement:
--   The R construction uses the mk mem jacobson property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/AcrisKummerUnits/ValuationOfValuationModSquare.lean#L14-L19

import Mathlib
import Definitions.hex_c9.hex_6c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_TwistAcrisZeroPreservesFiltration
import Definitions.hex_30.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ValuationOfValuationModSquare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.R
variable {S : Type} [CommRing S]

theorem CrystallineSemistableComparison.R.mk_mem_jacobson {ϖ : S} (h : ϖ ∈ (⊥ : Ideal S).jacobson) (I : Ideal S) :
    Ideal.Quotient.mk I ϖ ∈ (⊥ : Ideal (S ⧸ I)).jacobson := by sorry
