-- Prove2me | Theorems.hex_b2.hex_e0.Thm_GlobalTheory_SmallJumpExample_count_eq
-- name    : GlobalTheory.SmallJumpExample.count_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:22.655147+00:00
-- url     : https://prove2.me/theorems/b2e06b76-ec43-52be-b62b-d29778560ce4
-- title:
--   Small Jump Example: count eq
-- statement:
--   The Small Jump Example construction uses the count eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L70-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeckeCharacterExamples/SecondTwistCrystallineSmallOfJumpsOfCrys.lean#L70-L75

import Mathlib
import Definitions.hex_79.hex_14.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BlockSumMultiplicities
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLetterOfLocalEmbedding
import Definitions.hex_ed.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SecondTwistSmallIffExactlyAtAndFinClause
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_44.hex_f1.Def_Development_AbelianVarietyTheory_Counterexamples_HeckeCharacterExamples_SecondTwistCrystallineSmallOfJumpsOfCrys
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SmallJumpExample
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.FrobeniusOrbits GlobalTheory.HTW GlobalTheory.IndefiniteRowSideFullHecke
open scoped Formalism.Per
variable {D : D7} (L : SizeData₂ D)

theorem GlobalTheory.SmallJumpExample.count_eq (g : D.R.GG) (j : Fin D.R.m) (s : Bool)
    (h : (etaHat L : ℤ) < szT (hcAt D g) j s) :
    ((jT2 (hcAt D g) j s).filter fun u : ℤ => |u| ≤ (etaHat L : ℤ)).card = D.R.m := by sorry
