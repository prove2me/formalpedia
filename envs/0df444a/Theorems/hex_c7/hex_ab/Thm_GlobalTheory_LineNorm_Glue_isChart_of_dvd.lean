-- Prove2me | Theorems.hex_c7.hex_ab.Thm_GlobalTheory_LineNorm_Glue_isChart_of_dvd
-- name    : GlobalTheory.LineNorm.Glue.isChart_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:55.025732+00:00
-- url     : https://prove2.me/theorems/c7ab1250-aacd-54f3-ada8-1110b36e3701
-- title:
--   Glue: is Chart of dvd
-- statement:
--   The Glue construction uses the is Chart of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMax.lean#L95-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FromModelOfLocMax.lean#L95-L127

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_f9.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGeneratingStatement
import Definitions.hex_b5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularOfValuationBoundedAtPointsStatement
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLeOfIsAlgebraic
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_5c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelOfLocMax
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Glue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {Δ : Y.Dv} {t : Y.X → Y.Fnˣ} {φ : PtFn Y}

theorem GlobalTheory.LineNorm.Glue.isChart_of_dvd (ht : ∀ y, Δ.IsEqn y (t y)) {M N : TrueGeo.Model Y} (π : N.X ⟶ M.X) (hπ : N.j ≫ π = M.j)
    {V : M.X.Opens} {d n : ℕ} {s : Fin n → Y.Fn} (hs : Generates M t V d s)
    (hφ : ∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y) (yt : Sp e.O ⟶ M.X),
      spMap e.O.subtype ≫ yt = y.1 ≫ M.j → ⊤ ≤ yt ⁻¹ᵁ V →
      (d : ℝ) * φ v e y = Real.log (⨆ i, e.w (valAt y.1 (s i * (((t (below y.1))⁻¹ ^ d : Y.Fnˣ) : Y.Fn)))))
    {i : Fin n} {W : N.X.Opens} (hi : s i ≠ 0)
    (hg : ∀ k, ∃ g : Γ(N.X, W), ∀ h : genericPoint Y.X ∈ N.j ⁻¹ᵁ W,
      fnOf (N.j ⁻¹ᵁ W) h (N.j.app W g) * s i = s k) :
    IsChart N Δ t φ d (W ⊓ π ⁻¹ᵁ V) (Units.mk0 (s i) hi) := by sorry
