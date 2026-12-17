-- Prove2me | Theorems.hex_4c.hex_df.Thm_GlobalTheory_GrCl_exists_step
-- name    : GlobalTheory.GrCl.exists_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:27:04.135+00:00
-- url     : https://prove2.me/theorems/4cdf9bf4-75b7-5697-b3f8-f6f9393add5d
-- title:
--   Gr Cl: exists step
-- statement:
--   The Gr Cl construction uses the exists step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFlagClosure.lean#L56-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFlagClosure.lean#L56-L124

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_a9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingHomExtValuationSubring
import Definitions.hex_f9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAtlasRefiningCocycle
import Definitions.hex_24.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasModelComparisonStatement
import Definitions.hex_5a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsOfMapStatement
import Definitions.hex_4c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsModelOfAtlasStatement
import Definitions.hex_12.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatePolynomialsSurjectiveStatement
import Definitions.hex_86.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinateLinearRelationStatement
import Definitions.hex_d0.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellCoordinatesBaseChangeStatement
import Definitions.hex_a3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellsOfChartsPolynomialStatement
import Definitions.hex_c6.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlanarOfDenseCarriersStatement
import Definitions.hex_4f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtlasLatticeCoordinatesStatement
import Definitions.hex_26.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellAtlasFromLatticeStatement
import Definitions.hex_54.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatticeCoordinatesStepStatement
import Definitions.hex_5b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasPullbackStatement
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeStepAtlasRefinementStatement
import Definitions.hex_33.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagClosure
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
open Classical

theorem GlobalTheory.GrCl.exists_step (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (Z : Mdl Y i₀) (t : Step Y i₀) (ht : ∃ g, IsMap Z t.B g) :
    ∃ Z' : Mdl Y i₀, Z'.i = Z.i ∧ Z'.ty = Function.update Z.ty t.σ (insert t.k (Z.ty t.σ)) ∧ (∃ f, IsMap Z' Z f) ∧
      t.Holds Z' ∧ ∀ Z'' : Mdl Y i₀, (∃ g, IsMap Z'' Z g) → t.Holds Z'' → ∃ h, IsMap Z'' Z' h := by sorry
