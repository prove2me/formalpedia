-- Prove2me | Theorems.hex_8e.hex_5c.Thm_GlobalTheory_TheoremT_liftF_of_isGood
-- name    : GlobalTheory.TheoremT.liftF_of_isGood
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:41.647829+00:00
-- url     : https://prove2.me/theorems/8e5c334e-8adc-5737-8ee1-f3fa101ec794
-- title:
--   Theorem T: lift F of is Good
-- statement:
--   The Theorem T construction uses the lift F of is Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftSurjectionGoodCrystallineLattices.lean#L27-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LiftSurjectionGoodCrystallineLattices.lean#L27-L107

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_2d.hex_11.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_AdmissibleSignatures
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_39.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineClassFromMonodromyKernelElementStatement
import Definitions.hex_99.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDivisibilityOfDescentDatumStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusPotentialCocycleClassStatement
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftingTheoremPhiModulesExactTripleStatement
import Definitions.hex_f9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZetaMemPowInvPhiModuleLatticeStatement
import Definitions.hex_1f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisClassOfMonodromyEqZeroStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameBreuilKisinDatumExistsStatement
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGoodLatticeKernelOfSurjectionGoodLatticeStatement
import Definitions.hex_3b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleTameDescentGoodLatticeStatement
import Definitions.hex_c7.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeHomLiftsBreuilKisinDescentHomStatement
import Definitions.hex_ec.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLatticesStatement
import Definitions.hex_06.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftSurjectionGoodCrystallineLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TheoremT
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.TheoremT.liftF_of_isGood : GlobalTheory.Published.BhattScholzeCrystallineLattices → GlobalTheory.Published.FontaineBcris → ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (Pl : LocPrime l) (AI : LocAinf l Pl), IsStd Pl AI → ∀ (N η H : ℕ) (Sig : Finset (ZMod e)) (U : Finset ℤ), GlobalTheory.IndefiniteRowSideFullHecke.ConductorExponents.Numerics l e N η H Sig U → ∀ (T₁ T₂ : QLat LL) (g : LatHom T₁.L T₂.L), g.Onto → IsGood a ϖ Pl T₁ Sig U → IsGood a ϖ Pl T₂ Sig U → g.LiftF (Pl.PD (Formalism.MainNotions.ElementDenominator.qlExt l)) (7 * (N * maxPeriod l Sig + η * (N + maxPeriod l Sig))) := by sorry
