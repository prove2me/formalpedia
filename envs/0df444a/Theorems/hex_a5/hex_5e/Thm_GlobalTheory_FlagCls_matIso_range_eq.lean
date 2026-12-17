-- Prove2me | Theorems.hex_a5.hex_5e.Thm_GlobalTheory_FlagCls_matIso_range_eq
-- name    : GlobalTheory.FlagCls.matIso_range_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:26:12.928492+00:00
-- url     : https://prove2.me/theorems/a55eb0a1-3d79-50de-834e-9404efea3de9
-- title:
--   Flag Cls: mat Iso range eq
-- statement:
--   The Flag Cls construction uses the mat Iso range eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixTransportFibre.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagMatrixTransportFibre.lean#L26-L42

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoPullbackOfIsOpenImmersion
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_dc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixTransportFibre
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls
open GlobalTheory.TangentOrigin
variable {K : Type} [Field K]

theorem GlobalTheory.FlagCls.matIso_range_eq {P Q : (Sp K).Modules} (u : P ⟶ Q) [Mono u] {k : ℕ} (hP : IsVB P k) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = k) (v : ι → Γ(Q, ⊤))
    (h : ∀ t, u.app ⊤ t ∈ Submodule.span Γ(Sp K, ⊤) (Set.range v)) :
    LinearMap.range (QCoh.appLinear u ⊤) = Submodule.span Γ(Sp K, ⊤) (Set.range v) := by sorry
