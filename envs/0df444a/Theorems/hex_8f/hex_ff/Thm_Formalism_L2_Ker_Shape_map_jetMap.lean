-- Prove2me | Theorems.hex_8f.hex_ff.Thm_Formalism_L2_Ker_Shape_map_jetMap
-- name    : Formalism.L2.Ker.Shape.map_jetMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:16:40.294296+00:00
-- url     : https://prove2.me/theorems/8fffde88-99bd-5465-bf77-119e1bd2f816
-- title:
--   Shape: map jet Map
-- statement:
--   The Shape construction uses the map jet Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BlockShape.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/BlockShape.lean#L66-L71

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

theorem Formalism.L2.Ker.Shape.map_jetMap {L : Type} [Field L] (σ : K →+* L) (J : (DVar ι a b →₀ ℕ) → K) (n : ι → ℕ) (P : Pol K ι a) :
    MvPolynomial.map σ (jetMap J n P) =
      jetLin (fun m => σ (J m)) (subD L ι a b (MvPolynomial.map σ P * ∏ τ, frDet L a τ ^ n τ)) := by sorry
