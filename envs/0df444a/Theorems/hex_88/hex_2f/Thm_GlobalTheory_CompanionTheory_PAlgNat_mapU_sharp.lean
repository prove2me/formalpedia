-- Prove2me | Theorems.hex_88.hex_2f.Thm_GlobalTheory_CompanionTheory_PAlgNat_mapU_sharp
-- name    : GlobalTheory.CompanionTheory.PAlgNat.mapU_sharp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:21.034473+00:00
-- url     : https://prove2.me/theorems/882f05e1-c442-51e2-8b4b-c17830431dc0
-- title:
--   PAlg Nat: map U sharp
-- statement:
--   The PAlg Nat construction uses the map U sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FunctorialityOfPeriodRingMaps.lean#L27-L30

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_d3.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctorialityOfPeriodRingMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PAlgNat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.PAlgNat.mapU_sharp {A B : PAlg l} (f : A ⟶ B) (a : A.A) :
    mapU f (A.sharp a) = B.sharp (Hom.f f a) := by sorry
