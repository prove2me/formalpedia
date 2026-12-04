-- Prove2me | Theorems.hex_a0.hex_3d.Thm_Formalism_L2_Col_FrameAt_expand
-- name    : Formalism.L2.Col.FrameAt.expand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:36.612091+00:00
-- url     : https://prove2.me/theorems/a03d6959-c784-5acc-975b-57b296d41cd2
-- title:
--   Frame At: expand
-- statement:
--   The Frame At construction uses the expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L174-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CmUnramifiedOfFieldConditions.lean#L174-L195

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
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.Col.FrameAt.expand {w : HeightOneSpectrum (𝓞 K)} {N : Submodule (𝓞 K) V} {n : ℕ}
    {β : V → (Fin n → 𝓞 K ⧸ w.asIdeal)} (h : FrameAt w N β) {A : Type} [AddCommGroup A]
    [Module (𝓞 K ⧸ w.asIdeal) A] {g : V → A} (hg : LinOn w N g) (y : Fin n → V) (hy : ∀ i, y i ∈ N)
    (hβy : ∀ i, β (y i) = Pi.single i 1) {x : V} (hx : x ∈ N) : g x = ∑ i, β x i • g (y i) := by sorry
