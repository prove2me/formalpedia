-- Prove2me | Theorems.hex_79.hex_40.Thm_GlobalTheory_InvertIdeal_exists_family
-- name    : GlobalTheory.InvertIdeal.exists_family
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:06:05.344193+00:00
-- url     : https://prove2.me/theorems/7940749e-7d66-5a2e-9903-7fadc43e86e7
-- title:
--   Invert Ideal: exists family
-- statement:
--   The Invert Ideal construction uses the exists family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelRefinementGenerating.lean#L198-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsModelRefinementGenerating.lean#L198-L269

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_da.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelRefinementGenerating
import Theorems.hex_82.hex_6e.Thm_GlobalTheory_GeneratorLaw_Rep_exists_family
import Theorems.hex_ee.hex_47.Thm_GlobalTheory_StabFlat_exists_family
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CechPic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LineNorm GlobalTheory.TrueGeo.SmallSec
open GlobalTheory GlobalTheory.InvertIdeal
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.InvertIdeal.exists_family {Y : Var F} (M : TrueGeo.Model Y) (Δ : Y.Dv) (t : Y.X → Y.Fnˣ) (V : M.X.Opens) (d n : ℕ)
    (s : Fin n → Y.Fn) (z : M.X) (ht : ∀ y, Δ.IsEqn y (t y)) (hz : z ∈ V) (hs : Generates M t V d s) :
    ∃ (V' : M.X.Opens) (h : genericPoint Y.X ∈ M.j ⁻¹ᵁ V') (E : Y.Dv) (m : ℕ) (w : Fin (m + 1) → Y.H0 E),
      z ∈ V' ∧ V' ≤ V ∧ (∀ x, ∃ a, E.GeneratesAt x (w a : Y.Fn)) ∧ (∀ k, ∃ a, (w a : Y.Fn) = s k) ∧
      ∀ a, ∃ c : Fin n → Γ(M.X, V'), (w a : Y.Fn) = ∑ k, fnOf _ h (M.j.app V' (c k)) * s k := by sorry
