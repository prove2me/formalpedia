-- Prove2me | Theorems.hex_b0.hex_63.Thm_Formalism_L2_Ker_Shape_map_frDet
-- name    : Formalism.L2.Ker.Shape.map_frDet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:16:34.360309+00:00
-- url     : https://prove2.me/theorems/b0639804-7f72-5ba0-add3-c5e74c15c56e
-- title:
--   Shape: map fr Det
-- statement:
--   The Shape construction uses the map fr Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BlockShape.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BlockShape.lean#L44-L50

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_49.hex_70.Def_Formalism_ThetaSupremumBounds_StatementE
import Definitions.hex_49.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BlockShape
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Shape
open Formalism.BasicNotions Formalism.L2.Ker Formalism.L2.DIV Formalism.L2.Col
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.Shape.map_frDet {L : Type} [Field L] (σ : K →+* L) (τ : ι) :
    MvPolynomial.map σ (frDet K a τ) = frDet L a τ := by sorry
