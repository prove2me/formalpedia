-- Prove2me | Theorems.hex_b8.hex_18.Thm_GlobalTheory_KerExpCrys_finite_Ks
-- name    : GlobalTheory.KerExpCrys.finite_Ks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:41:30.242483+00:00
-- url     : https://prove2.me/theorems/b8184a18-bba7-5145-be06-811d1c719ab8
-- title:
--   Ker Exp Crys: finite Ks
-- statement:
--   The Ker Exp Crys construction uses the finite Ks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryBcrisOfDualExponentialZero.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoboundaryBcrisOfDualExponentialZero.lean#L13-L27

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_6c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialKernelCyclotomicCocyclesStatement
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoboundaryBcrisOfDualExponentialZero
import Theorems.hex_f4.hex_3a.Thm_GlobalTheory_Cyc_DiffSmall_finite_Ks
import Theorems.hex_2e.hex_2e.Thm_GlobalTheory_Cyc_TwistLift_finite_Ks
import Theorems.hex_23.hex_a9.Thm_GlobalTheory_TateDecomp_finite_Ks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc
open GlobalTheory GlobalTheory.KerExpCrys

theorem GlobalTheory.KerExpCrys.finite_Ks {l : ℕ} [Fact l.Prime] (K : FinExt l) (j : ℕ) :
    FiniteDimensional ℚ_[l] (Ks K j) := by sorry
