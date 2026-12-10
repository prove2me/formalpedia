-- Prove2me | Theorems.hex_a6.hex_82.Thm_PositivityTheory_UnitarySelfGeneration_RA_norm_alg
-- name    : PositivityTheory.UnitarySelfGeneration.RA.norm_alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T19:35:57.708015+00:00
-- url     : https://prove2.me/theorems/a682bc2c-ce54-52fc-bc99-bf52208fee0f
-- title:
--   RA: norm alg
-- statement:
--   The RA construction uses the norm alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchC.lean#L65-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchC.lean#L65-L74

import Mathlib
import Definitions.hex_e6.hex_5a.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchA
import Definitions.hex_59.hex_30.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchB
import Definitions.hex_66.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompactificationCompEquivStatement
import Definitions.hex_eb.hex_54.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchC
import Theorems.hex_dd.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_Small_ReadFinTest_hasVal_unique
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_4e.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_DVR_hasVal_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open AlgebraicGeometry CategoryTheory
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
open GlobalTheory.CompanionTheory.Ar.Rec.FinRd
open GlobalTheory.CompanionTheory.Ar.Small.ReadFinTest (hasVal_unique)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {SS : Finset ℕ} {RM : Top.RootModel (CMType H) (Dw.p + Dw.q)}
  {Sys : PB.AnSys (Top.dimFl (CMType H) (Dw.p + Dw.q)) (Option (RootIx Dw))} {Fx : FixedData Y Sys}
  {Or : RootOrigin Y SS RM Fx}

theorem PositivityTheory.UnitarySelfGeneration.RA.norm_alg {I : Type} [Fintype I] (T T₀ h K : I → ℝ) (sg ex n : I → ℤ) (hT : ∀ i, 0 < T i)
    (hs : ∀ i, sg i * sg i = 1) (hn : ∀ i, n i = -(sg i * ex i)) :
    (∏ i, T i ^ ex i) * ∏ i, ((K i * (T i * T₀ i)) ^ sg i * h i) ^ n i =
      (∏ i, h i ^ n i) * (∏ i, K i ^ (-ex i)) * ∏ i, T₀ i ^ (-ex i) := by sorry
