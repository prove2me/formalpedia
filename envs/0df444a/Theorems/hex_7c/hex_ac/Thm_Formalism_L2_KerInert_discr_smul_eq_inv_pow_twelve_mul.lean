-- Prove2me | Theorems.hex_7c.hex_ac.Thm_Formalism_L2_KerInert_discr_smul_eq_inv_pow_twelve_mul
-- name    : Formalism.L2.KerInert.discr_smul_eq_inv_pow_twelve_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:30:09.258233+00:00
-- url     : https://prove2.me/theorems/7cac2237-5c4f-592d-8e3b-0aa6f256f5b9
-- title:
--   Ker Inert: discr smul eq inv pow twelve mul
-- statement:
--   The Ker Inert construction uses the discr smul eq inv pow twelve mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/CurveIdealPrimeReduction.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/CurveIdealPrimeReduction.lean#L89-L91

import Mathlib
import Definitions.hex_86.hex_a4.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCc
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_5c.hex_b3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_InertPrime
import Definitions.hex_f1.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticInvariants_QuadPolyIrreducible
import Definitions.hex_68.hex_86.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_GenBase
import Definitions.hex_c6.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_CurveIdealPrimeReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions
open scoped Pointwise
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.MainNotions

theorem Formalism.L2.KerInert.discr_smul_eq_inv_pow_twelve_mul (Λ : AddSubgroup ℂ) (c : ℂ) (hc : c ≠ 0) :
    TaylorLogMetric.discr (c • Λ) = (c ^ 12)⁻¹ * TaylorLogMetric.discr Λ := by sorry
