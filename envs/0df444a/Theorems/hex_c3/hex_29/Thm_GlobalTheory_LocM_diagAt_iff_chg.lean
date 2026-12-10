-- Prove2me | Theorems.hex_c3.hex_29.Thm_GlobalTheory_LocM_diagAt_iff_chg
-- name    : GlobalTheory.LocM.diagAt_iff_chg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:41:54.556867+00:00
-- url     : https://prove2.me/theorems/c329d07a-30ea-5cde-9700-06099762324c
-- title:
--   Loc M: diag At iff chg
-- statement:
--   The Loc M construction uses the diag At iff chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentVec.lean#L214-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/LinearIndependentVec.lean#L214-L223

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVec
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.GradedPieces
open GlobalTheory.CechPic (cls)
open GlobalTheory GlobalTheory.LocM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
variable {Z : Mdl Y i₀}
variable (hZ : HasDR Z) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ)

theorem GlobalTheory.LocM.diagAt_iff_chg (c c' : IntChart Z) {k : Type} [Field k] (φ : Γ(Z.X, c.U) →+* k) (φ' : Γ(Z.X, c'.U) →+* k)
    (hx : spMap φ ≫ c.aff.fromSpec = spMap φ' ≫ c'.aff.fromSpec) (σ : E →+* ℂ) (d : Fin (Dw.mult σ) → k) :
    DiagAt (Y Z.i).t (spMap φ ≫ c.aff.fromSpec ≫ Z.π) (c'.w.bc φ' σ) (c.w.bc φ σ) d ↔
      d = fun a => valR (spMap φ ≫ c.aff.fromSpec) _ (c.chg c' hZ σ a a) := by sorry
