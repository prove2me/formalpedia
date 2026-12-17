-- Prove2me | Theorems.hex_4b.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Plug_FinLink_frame_of_birOn
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.FinLink.frame_of_birOn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:23:37.220948+00:00
-- url     : https://prove2.me/theorems/4b21295d-7642-5cea-9e9a-f7563368a710
-- title:
--   Fin Link: frame of bir On
-- statement:
--   The Fin Link construction uses the frame of bir On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodOriginModelComponentBound.lean#L143-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GoodOriginModelComponentBound.lean#L143-L183

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_da.hex_18.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GeoReadOfGeo
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_fc.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameSectionBound
import Definitions.hex_d5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameLawsOfModuli
import Definitions.hex_53.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginComponentSectionsStatement
import Definitions.hex_d5.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GoodOriginModelComponentBound
import Theorems.hex_b3.hex_10.Thm_GlobalTheory_ShFam_Descent_BM_evR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinLink
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.CompanionTheory.Ar.Plug.FinLink.frame_of_birOn {h : GenFrEx Xo c} (hT : GenFromTest Xo c h) {Z : Comp Xo c} {L : Type} [Field L]
    [Algebra c.F L] (y : FrPt Xo c L) (φ : Om Z →ₐ[c.F] L) (t : Ix Dw → Lˣ)
    (hrd : ∀ (a : WZ E), ∀ f ∈ GlobalTheory.CompanionTheory.Ar.Rec.secZ Xo c a,
      evR Xo c f y = ((∏ i, t i ^ GlobalTheory.CompanionTheory.Ar.Rec.exZ Dw a i : Lˣ) : L) * φ (evC h Z f))
    (hE : ∀ Z' : Comp Xo c, ∃ ε ∈ GlobalTheory.CompanionTheory.Ar.Rec.secZ Xo c (0 : WZ E), evC h Z' ε = 1 ∧
      ∀ Z'', Z'' ≠ Z' → evC h Z'' ε = 0)
    {a : WZ E} {N : ℕ} {g : Fin (N + 1) → Rul Xo c} (hg : ∀ j, g j ∈ GlobalTheory.CompanionTheory.Ar.Rec.secZ Xo c a)
    (hB : BirOn h Z g) :
    ∃ (w : FrPt Xo c L) (t' : Ix Dw → Lˣ), FrMap φ (genFr h Z) w ∧ FrBor t' w y := by sorry
