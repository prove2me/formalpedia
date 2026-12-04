-- Prove2me | Theorems.hex_a4.hex_b1.Thm_GlobalTheory_KerStd_UnitaryMat_subst_atLin
-- name    : GlobalTheory.KerStd.UnitaryMat.subst_atLin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:44:32.473113+00:00
-- url     : https://prove2.me/theorems/a4b1c4fe-9f95-5c06-ae45-259cc3a8dec7
-- title:
--   Unitary Mat: subst at Lin
-- statement:
--   The Unitary Mat construction uses the subst at Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryMatrixOfOrthonormalLocalBasisAllPlaces.lean#L254-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitaryMatrixOfOrthonormalLocalBasisAllPlaces.lean#L254-L282

import Mathlib
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_59.hex_62.Def_Formalism_LocalRingCardinality_FactDelDualNabla
import Definitions.hex_97.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsKurFrobTauEmbPosPl
import Definitions.hex_71.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfValuationLeOne
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Definitions.hex_4c.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepTrace
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryMatrixOfOrthonormalLocalBasisAllPlaces
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_d3.hex_22.Thm_GlobalTheory_PadicPlaceBound_norm_int_le_one
import Theorems.hex_42.hex_2a.Thm_GlobalTheory_PadicPlaceBound_norm_prime_padicComplex
import Theorems.hex_8f.hex_91.Thm_GlobalTheory_PadicPlaceBound_smallIdeal_isPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open Formalism.L2.KerInert.RepFrame (lamB lamBc LamONB)
open GlobalTheory.PadicPlaceBound (smallIdeal norm_int_le_one smallIdeal_isPrime norm_prime_padicComplex)
open scoped Pointwise
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.UnitaryMat
variable {D : D7} {p : ℕ} [Fact p.Prime]
variable {p : ℕ} [Fact p.Prime] {κ ν ι : Type} [Finite κ] [Fintype ν] [Fintype ι]

theorem GlobalTheory.KerStd.UnitaryMat.subst_atLin {s : Type} [Fintype s] [Finite s] (m : s → ν → ℂ_[p]) (t : s → ι → ℂ_[p]) (g : ι → ν → ℂ_[p]) (c : ℂ_[p])
    (h : ∀ k j, m k j * c = ∑ i, t k i * g i j) (G : MvPowerSeries s ℂ_[p]) :
    (MvPowerSeries.subst (fun v : ν => (MvPowerSeries.C c * MvPowerSeries.X v : MvPowerSeries ν ℂ_[p]))
      (atLin m (fun j => MvPowerSeries.X j) G) : MvPowerSeries ν ℂ_[p]) =
    MvPowerSeries.subst (fun i : ι => (∑ j, MvPowerSeries.C (g i j) * MvPowerSeries.X j : MvPowerSeries ν ℂ_[p]))
      (MvPowerSeries.subst (fun k : s => (∑ i, MvPowerSeries.C (t k i) * MvPowerSeries.X i : MvPowerSeries ι ℂ_[p])) G :
        MvPowerSeries ι ℂ_[p]) := by sorry
