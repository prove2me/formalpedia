-- Prove2me | Theorems.hex_74.hex_f2.Thm_GlobalTheory_SstTwist_ineTriv_of_isSst
-- name    : GlobalTheory.SstTwist.ineTriv_of_isSst
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:10:28.203525+00:00
-- url     : https://prove2.me/theorems/74f232af-319b-5eb9-bafa-33e25c32973a
-- title:
--   Sst Twist: ine Triv of is Sst
-- statement:
--   The Sst Twist construction uses the ine Triv of is Sst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSemistableAtPlaceTwistCrystallineCharacter.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsSemistableAtPlaceTwistCrystallineCharacter.lean#L27-L40

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WdParameterMonodromyZeroIffPotentiallyCrystallin
import Definitions.hex_f8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemClosureMulVOfFinrankEq
import Definitions.hex_79.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsFrobSSWdRep
import Definitions.hex_d7.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GaloisRepConjInvariant
import Definitions.hex_fb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPstOfIsSst
import Definitions.hex_b2.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotSemistableOfPotCrystallineDecompositionGroup
import Definitions.hex_34.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DmulMulDRight
import Definitions.hex_94.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamCharacterTwistIffLocalEmbedding
import Definitions.hex_61.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RepERankOne
import Definitions.hex_40.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPeriodProductEqOfInvertibleCharacter
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsInvertibleDPstPotSemistableCharacter
import Definitions.hex_d0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSemistableAtPlaceTwistCrystallineCharacter
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.GalOfCusp
open TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.SstTwist
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K L : FinExt l}
  {V : Type} [AddCommGroup V] [Module ↥L.1 V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] ↥L.1 V]

theorem GlobalTheory.SstTwist.ineTriv_of_isSst [FiniteDimensional ↥L.1 V] (ρ : Representation ↥L.1 ↥(GK K) V) (hV : IsPst P ρ)
    (hs : IsSst P ρ) : GlobalTheory.PstLaws.IneTriv P ρ := by sorry
