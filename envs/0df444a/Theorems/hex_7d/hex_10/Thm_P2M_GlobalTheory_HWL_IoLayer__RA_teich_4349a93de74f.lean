-- Prove2me | Theorems.hex_7d.hex_10.Thm_P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f
-- name    : P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:45.678527+00:00
-- url     : https://prove2.me/theorems/7d10b52a-d21b-5dd9-a141-2c8c116ce9dd
-- title:
--   P2 M Global Theory HWL Io Layer  RA teich 4349a93de74f: P2 M Global Theory HWL Io Layer  RA teich 4349a93de74f
-- statement:
--   The P2 M Global Theory HWL Io Layer  RA teich 4349a93de74f construction uses the P2 M Global Theory HWL Io Layer  RA teich 4349a93de74f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L421-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqTeichmullerOfFrobenius.lean#L421-L426

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstantCoeffTeichSub
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLawsStatement
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_68.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootOfUnityPrimeToTeichmullerLift
import Definitions.hex_c8.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTeichmullerOfFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.IoLayer
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P)

theorem P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f (LL : FinExt l) (x : OCb l) :
    φRA LL ((1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l x) =
      (1 : ↥(OL LL)) ⊗ₜ[ℤ_[l]] WittVector.teichmuller l (x ^ l) := by sorry

alias «GlobalTheory».«HWL».«IoLayer».«φRA_teich» := P2M_GlobalTheory_HWL_IoLayer__RA_teich_4349a93de74f
