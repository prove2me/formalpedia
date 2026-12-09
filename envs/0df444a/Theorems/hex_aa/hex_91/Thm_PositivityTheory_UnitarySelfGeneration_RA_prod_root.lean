-- Prove2me | Theorems.hex_aa.hex_91.Thm_PositivityTheory_UnitarySelfGeneration_RA_prod_root
-- name    : PositivityTheory.UnitarySelfGeneration.RA.prod_root
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T18:23:24.25496+00:00
-- url     : https://prove2.me/theorems/aa91848a-4dbd-559a-aca2-94940653be2d
-- title:
--   RA: prod root
-- statement:
--   The RA construction uses the prod root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchB.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/YReadArchB.lean#L66-L68

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_be.hex_a2.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LeadMinorSmulOne
import Definitions.hex_59.hex_30.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_YReadArchB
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
noncomputable section
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.RA
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ} {U : Unf Xo c σ r}

theorem PositivityTheory.UnitarySelfGeneration.RA.prod_root {M : Type} [CommMonoid M] (F : (Σ τ, Fin (Dw.mult τ)) → M) :
    ∏ s, F s = ∏ ρ : RootIx Dw, F (FinRd.labelSig Dw (HodgeCpt.rootIdx Dw ρ)) := by sorry
