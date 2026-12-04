-- Prove2me | Theorems.hex_d5.hex_eb.Thm_GlobalTheory_ColPeriod_datumAt_prod
-- name    : GlobalTheory.ColPeriod.datumAt_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:23:51.638748+00:00
-- url     : https://prove2.me/theorems/d5eb5de7-ad32-5778-8ec6-b5d2116f0717
-- title:
--   Col Period: datum At prod
-- statement:
--   The Col Period construction uses the datum At prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfMemZmu.lean#L123-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ValuationLeOneOfMemZmu.lean#L123-L167

import Mathlib
import Definitions.hex_76.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeFactsAt
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_64.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainWideTwistTransport
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory.IndefiniteRowSideFullHecke.FourierColumnIndicator (FnModAt FnMod facTop facPen Zmu)
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (StdOver IsFrames)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis)
variable {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}

theorem GlobalTheory.ColPeriod.datumAt_prod (hPr : Pr.Ok) (hc : cst.Ok) (u : Pr.Word) (i : Fin 2) (w : HeightOneSpectrum (𝓞 X.K)) {a b : ℕ}
    {SG SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (d : Deco X.E a (Pr.vT u) SG) {d' : Deco X.E b (Pr.vT u) SG'} (hd' : d'.Ok)
    (Φ : rowSG Pr sel mu → HomE X.E a b → X.K) (hg : ∀ P, P.1 ∈ Pr.vGs → FnModAt P.1 d.N d'.N (Φ P))
    (hq : ∀ P, P.1 ∉ Pr.vGs → AwayAt P.1 w cst.B d.N d'.N (Φ P)) :
    DatumAt (Pr.vG i) (Sall sel mu u) (Pr.g i) (cBof sel mu cst u) w d.N d'.N
      fun x => phiT X.K d d' x * ∏ P, Φ P x := by sorry
