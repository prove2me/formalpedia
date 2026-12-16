-- Prove2me | Theorems.hex_8f.hex_55.Thm_GlobalTheory_LocM_StepBasis_isFrame_incl
-- name    : GlobalTheory.LocM.StepBasis.isFrame_incl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:33.036992+00:00
-- url     : https://prove2.me/theorems/8f55c5ff-2d9b-5927-bf50-e4576d8ede78
-- title:
--   Step Basis: is Frame incl
-- statement:
--   The Step Basis construction uses the is Frame incl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L122-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepHoldsLocalTangentFrames.lean#L122-L126

import Mathlib
import Definitions.hex_15.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EpsZeroCompOfIsTanAtG
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsCommonModOfIsDiag
import Definitions.hex_8e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueTangentOfValues
import Definitions.hex_ca.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvBaseChange
import Definitions.hex_0c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TanEvLinearCombination
import Definitions.hex_76.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepHoldsLocalTangentFrames
import Theorems.hex_48.hex_fc.Thm_GlobalTheory_LieMet_left_pushE
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext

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
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv TanM)
open scoped MonObj
open GlobalTheory.LieMet (tanOf isTan_tv tan_ext pushE left_pushE isTan_map)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.StepBasis
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W}
  {i₀ : Idx H p}

theorem GlobalTheory.LocM.StepBasis.isFrame_incl {Z : Mdl Y i₀} {V : Z.X.Opens} {n : ℕ} {m : Fin n → Γ((Lat.top Z).N.toMod, V)} (hm : VB.IsFrame m) :
    VB.IsFrame fun l => (Lat.top Z).N.incl.app V (m l) := by sorry
