-- Prove2me | Theorems.hex_4c.hex_b8.Thm_GlobalTheory_ShareOn_NearFrames_eventually_comp
-- name    : GlobalTheory.ShareOn.NearFrames.eventually_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:36:47.134123+00:00
-- url     : https://prove2.me/theorems/4cb8fa33-6e1d-597d-b0c8-6def46cfe4b6
-- title:
--   Near Frames: eventually comp
-- statement:
--   The Near Frames construction uses the eventually comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesNearbyFramesOfDense.lean#L28-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesNearbyFramesOfDense.lean#L28-L65

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_e3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTransporterMovesFrameReadsInverse
import Definitions.hex_98.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniqueUpToTargetGroup
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Definitions.hex_bd.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameActionUpperTriangularBlockExists
import Definitions.hex_db.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesNearbyFramesOfDense
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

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
open GlobalTheory GlobalTheory.ShareOn GlobalTheory.ShareOn.NearFrames
open NumberField AlgebraicGeometry CategoryTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.PjFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}

theorem GlobalTheory.ShareOn.NearFrames.eventually_comp (hσ : GoodEmb c σ) (hU : IsUnf U) (ρ : Xo.X ⟶ Xo.X) (hρ : ρ ≫ Xo.s = Xo.s)
    {k k' : U.Comp} (z₀ : (U.X k).dom) (x₀ : (U.X k').dom) (h₀ : (U.un k' x₀).x = (U.un k z₀).x ≫ ρ) :
    ∀ᶠ z in nhds z₀, ∃ x : (U.X k').dom, (U.un k' x).x = (U.un k z).x ≫ ρ := by sorry
