-- Prove2me | Theorems.hex_ab.hex_e8.Thm_GlobalTheory_Published_GoodChernWeil_flag
-- name    : GlobalTheory.Published.GoodChernWeil.flag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T06:45:56.024113+00:00
-- url     : https://prove2.me/theorems/abe84195-9a24-5297-8589-5cf40d4d2fa4
-- title:
--   Good Chern Weil: flag
-- statement:
--   The Good Chern Weil construction uses the flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/MumfordProportionality.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/MumfordProportionality.lean#L32-L39

import Mathlib
import Definitions.hex_95.hex_28.Def_Formalism_DegreeFormula_Statement
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_12.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankRiemannRochNsmulHyperplane
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_bd.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AntisymmFibrePointTwo_890ee619b0804a3d
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Published
open AlgebraicGeometry CategoryTheory MvPolynomial GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric

theorem GlobalTheory.Published.GoodChernWeil.flag (h : GoodChernWeil) {F : Type} [Field F] {σ : F →+* ℂ} {X Y : Var F} {ι : Type} [Fintype ι]
    {m : ι → ℕ} {E : Fr (ratOf X) m 0} {E' : Fr (ratOf Y) m m} {φ : X.Fn →ₐ[F] Y.Fn} {f : Y.X ⟶ X.X} {gr : Root m → Y.Dv}
    (hf : Refines E E' φ f) (hg : IsGraded E' gr) {O : X.X.Opens} {H : Mat m X.Fn → CxPts X.str σ → Mat m ℂ}
    (hH : IsMetricOn E O H) (hG : IsGood E O H) {Q : MvPolynomial (Root m) ℝ} {R : MvPolynomial (ι × ℕ) ℝ}
    (hR : antisymm Q = chernRoots m R * rootDiscr m) : HasChernIntegral E O H R (Y.interPoly gr Q) := by sorry
