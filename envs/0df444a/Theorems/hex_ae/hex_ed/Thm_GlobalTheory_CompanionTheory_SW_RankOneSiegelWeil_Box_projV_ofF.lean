-- Prove2me | Theorems.hex_ae.hex_ed.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_Box_projV_ofF
-- name    : GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box.projV_ofF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:50:33.77905+00:00
-- url     : https://prove2.me/theorems/aeed70fc-0d24-518a-8f36-719afa576e67
-- title:
--   Box: proj V of F
-- statement:
--   The Box construction uses the proj V of F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionRayAsymptotic.lean#L103-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionRayAsymptotic.lean#L103-L111

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_ee.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptotic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box
open GlobalTheory.CompanionTheory.SW.WBox (cK)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box.projV_ofF (u : (AF F)ˣ) (hu : (u : AF F).2 = 1) (v : HeightOneSpectrum (𝓞 F)) (X : Fin 1 → Fin 1 → E) :
    projV v (projFin fun a i => ((ofF u : (AF F ⊗[F] E)ˣ) : AF F ⊗[F] E) * inclR (AF F) (X a i)) =
      ratTup (Fv F v) X := by sorry
