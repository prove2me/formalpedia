-- Prove2me | Theorems.hex_af.hex_0b.Thm_Formalism_L2_KerInert_AlgP_coeff_taylorMv_eq_of
-- name    : Formalism.L2.KerInert.AlgP.coeff_taylorMv_eq_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:43:18.299663+00:00
-- url     : https://prove2.me/theorems/af0b31d1-e51b-541e-9a21-3ba9854688c7
-- title:
--   Alg P: coeff taylor Mv eq of
-- statement:
--   The Alg P construction uses the coeff taylor Mv eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FourthTensorThetaEqKernel.lean#L251-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/FourthTensorThetaEqKernel.lean#L251-L269

import Mathlib
import Definitions.hex_0c.hex_05.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlg
import Definitions.hex_48.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_KerTransAll
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_e8.hex_a0.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BaseChangeCompatible
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_77.hex_e4.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_GeneralIntegrality
import Definitions.hex_58.hex_71.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsIntegralOfMemQbar
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open Formalism.L2.Th1.H (taylorMv tens4)
open Formalism.L2.KerInert.AlgP
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.KerInert.AlgP.coeff_taylorMv_eq_of (F : (ι → ℂ) → ℂ) (hF : AnalyticOnNhd ℂ F Set.univ) (ν : ι →₀ ℕ)
    (l : Fin ν.degree → ι) (hl : ∀ i, cnt l i = ν i) :
    ∃ r : ℚ, r ≠ 0 ∧ MvPowerSeries.coeff ν (taylorMv F) =
      (r : ℂ) * iteratedFDeriv ℂ ν.degree F 0 (fun j => Pi.single (l j) (1 : ℂ)) := by sorry
