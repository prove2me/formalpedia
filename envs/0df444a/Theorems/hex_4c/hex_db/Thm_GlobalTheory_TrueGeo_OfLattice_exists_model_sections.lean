-- Prove2me | Theorems.hex_4c.hex_db.Thm_GlobalTheory_TrueGeo_OfLattice_exists_model_sections
-- name    : GlobalTheory.TrueGeo.OfLattice.exists_model_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:51:48.181125+00:00
-- url     : https://prove2.me/theorems/4cdb1fd6-1268-5deb-a8fe-36a2688a1099
-- title:
--   Of Lattice: exists model sections
-- statement:
--   The Of Lattice construction uses the exists model sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L127-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NefFibOfIsGenerated.lean#L127-L187

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V leviV)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.ChartGlue
open scoped ContDiff
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.OfLattice
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.TrueGeo.OfLattice.exists_model_sections (Y : Var F) (Δ : Y.Dv) {n : ℕ} (w : Fin (n + 1) → Y.H0 Δ)
    (hw : ∀ x, ∃ a, Δ.GeneratesAt x (w a : Y.Fn)) :
    ∃ (M : TrueGeo.Model Y) (B : LB M.X) (_ : B.IsLB) (s : Fin (n + 1) → B.Sec) (r : (B.pull M.j).ι → Y.Fnˣ),
      ⨆ a, nonzeroLocus (s a) = ⊤ ∧ Presents Δ (B.pull M.j) r ∧
      ∀ a i (h : genericPoint Y.X ∈ (B.pull M.j).U i),
        (w a : Y.Fn) * r i = fnOf _ h ((secPull (s a) M.j).f i) := by sorry
