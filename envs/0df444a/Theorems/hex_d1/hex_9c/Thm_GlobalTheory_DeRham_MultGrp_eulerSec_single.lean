-- Prove2me | Theorems.hex_d1.hex_9c.Thm_GlobalTheory_DeRham_MultGrp_eulerSec_single
-- name    : GlobalTheory.DeRham.MultGrp.eulerSec_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:43:51.830674+00:00
-- url     : https://prove2.me/theorems/d19ce64a-ee22-5165-a416-7e61fdc0e844
-- title:
--   Mult Grp: euler Sec single
-- statement:
--   The Mult Grp construction uses the euler Sec single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormPrimNeZero.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormPrimNeZero.lean#L160-L163

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {R : Type} [CommRing R]

theorem GlobalTheory.DeRham.MultGrp.eulerSec_single (x : ULift.{0} ℤ) (r : R) :
    (eulerSec R (AddMonoidAlgebra.single x r)).fst = AddMonoidAlgebra.single x r ∧
      (eulerSec R (AddMonoidAlgebra.single x r)).snd = AddMonoidAlgebra.single x (r * x.down) := by sorry
