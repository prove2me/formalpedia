-- Prove2me | Theorems.hex_d5.hex_c4.Thm_GlobalTheory_LevRead_laU_eq
-- name    : GlobalTheory.LevRead.laU_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:56:29.924937+00:00
-- url     : https://prove2.me/theorems/d5c45057-7c12-58a8-aee7-a732c7dc9812
-- title:
--   Lev Read: la U eq
-- statement:
--   The Lev Read construction uses the la U eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L224-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverPullbackReadingEqUnitConstPowMul.lean#L224-L229

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverPullbackReadingEqUnitConstPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevRead
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.LevRead.laU_eq {l₂ : Level H} {Xo₂ : Moduli Dw l₂} {c₂ : Coeff l₂} {σ₂ : c₂.F →+* ℂ} {σ : c.F →+* ℂ}
    (U₂ : Unf Xo₂ c₂ σ₂ r) (U : Unf Xo c σ r) (k₂ : U₂.Comp) (k : U.Comp) (hp : (U₂.X k₂).p0 = (U.X k).p0)
    (hrel : relab c₂ σ₂ = relab c σ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (τ : E →+* ℂ) (h₂ : τ ∈ (U₂.X k₂).Ψ)
    (h₁ : τ ∈ (U.X k).Ψ) (i : Fin r) : laU U₂ a n k₂ ⟨τ, h₂⟩ i = laU U a n k ⟨τ, h₁⟩ i := by sorry
