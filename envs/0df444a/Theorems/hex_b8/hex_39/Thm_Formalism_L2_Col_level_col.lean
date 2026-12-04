-- Prove2me | Theorems.hex_b8.hex_39.Thm_Formalism_L2_Col_level_col
-- name    : Formalism.L2.Col.level_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:26:07.865153+00:00
-- url     : https://prove2.me/theorems/b8396235-8df4-5c19-bb35-cd469f4cf5d1
-- title:
--   Col: level col
-- statement:
--   The Col construction uses the level col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L688-L708
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L688-L708

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)

theorem Formalism.L2.Col.level_col (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hfk : X.f ≤ R.k) (u : Pr.Word)
    (Xu Γ Dstar lo hi : ℝ) (hXu : 0 < Xu) (hΓ : 1 ≤ Γ) (hD : 0 < Dstar)
    (hXD : Xu ^ (X.f * R.k) = Dstar / dstarC W Ch u)
    (hT1 : Xu * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) ≤ Pr.T u)
    (hT2 : (Pr.T u : ℝ) ≤ Xu * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) * (1 + 1 / ((X.f : ℝ) * R.k)))
    (hlo : lo ≤ Real.log Xu) (hhi : Real.log Xu ≤ hi) :
    Dstar * (Γ⁻¹) ^ 2 / 2 ≤ (finrank X.K (MfV W Ch u) : ℝ) ∧
      (finrank X.K (MfV W Ch u) : ℝ) ≤ Real.exp 1 * (Dstar * (Γ⁻¹) ^ 2) ∧
      Real.log (Pr.T u) ≤ hi + Real.log 2 ∧ lo - 2 * Real.log Γ / ((X.f : ℝ) * R.k) ≤ Real.log (Pr.T u) := by sorry
