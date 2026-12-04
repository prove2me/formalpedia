-- Prove2me | Theorems.hex_95.hex_ee.Thm_PositivityTheory_Rg_Rs_PExpFin_kl_act
-- name    : PositivityTheory.Rg.Rs.PExpFin.kl_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:07.663482+00:00
-- url     : https://prove2.me/theorems/95ee30f6-8adb-5148-b8c4-876c5c7ec220
-- title:
--   PExp Fin: kl act
-- statement:
--   The PExp Fin construction uses the kl act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L184-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PExpFin.lean#L184-L208

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_52.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermUnipotentIntegralVariant
import Definitions.hex_68.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAutomorphicCriterion
import Definitions.hex_db.hex_81.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PExpFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Polynomial Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs
open PositivityTheory.Rg.Rs.PExpFin
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {r : ℕ} [MeasurableSpace (BlockIx N r → Ad E)] [BorelSpace (BlockIx N r → Ad E)]
  (μ : Measure (BlockIx N r → Ad E)) [μ.IsAddHaarMeasure] (𝓕 : Set (BlockIx N r → Ad E))

theorem PositivityTheory.Rg.Rs.PExpFin.kl_act (h𝓕 : IsAddFundamentalDomain (ratN E N r) 𝓕 μ) {s : ℝ} {p : ℂ[X]} {φ : Sm E N}
    (hφ : IsAutForm φ) (h : Kl r s p (PositivityTheory.Affgl.CT.ct μ 𝓕 φ.1)) (o : Op E N) :
    Kl r s p (PositivityTheory.Affgl.CT.ct μ 𝓕 (act o φ).1) := by sorry
