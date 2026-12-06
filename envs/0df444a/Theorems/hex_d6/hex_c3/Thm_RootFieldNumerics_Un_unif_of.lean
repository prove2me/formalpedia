-- Prove2me | Theorems.hex_d6.hex_c3.Thm_RootFieldNumerics_Un_unif_of
-- name    : RootFieldNumerics.Un.unif_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:18:40.095055+00:00
-- url     : https://prove2.me/theorems/d6c3a3ef-4931-5ab7-bffc-65e080358732
-- title:
--   Un: unif of
-- statement:
--   The Un construction uses the unif of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagImmersion.lean#L77-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/FlagImmersion.lean#L77-L106

import Definitions.hex_97.hex_a8.Def_Development_WeilBound_CoreStatements_FlagImmersions_TopLeIffCentre
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagImmersion
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics RootFieldNumerics.Un
open AlgebraicGeometry CategoryTheory NumberField Filter Topology Matrix
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB

theorem RootFieldNumerics.Un.unif_of (hB : Biholo) (hLP : LocPer) (hT : Transport) (hFV : FrameVals) (hPM : PerMat) (hFI : FlagImm)
    (hC : CountGen) (hPot : PotLoc) (hPts : PtsFam) (hG : Top.Given) {E : Type} [Field E] [NumberField E] [IsCMField E]
    {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)}
    (hN : 1 ≤ D.p + D.q) {RM : Top.RootModel (CMType H) (D.p + D.q)}
    {Sys : AnSys (Top.dimFl (CMType H) (D.p + D.q)) (Option (RootIx D))} {Fx : FixedData Y Sys} (Or : RootOrigin Y ∅ RM Fx)
    (hJ : Or.Re.J = ⊤) (hd : Or.Fl.deg = 1) (hA : Ht.AmpleQ RM.y RM.A.a) :
    IsUniformised Sys.A Sys.open' D.p fun p => Sys.potH (some p) := by sorry
