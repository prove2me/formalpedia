-- Prove2me | Theorems.hex_54.hex_91.Thm_GlobalTheory_CompanionTheory_RankinSelbergQ_toZModPow_eq_of_congr
-- name    : GlobalTheory.CompanionTheory.RankinSelbergQ.toZModPow_eq_of_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:28.713843+00:00
-- url     : https://prove2.me/theorems/549140e3-0806-51a6-b249-382b2fcbee5e
-- title:
--   Rankin Selberg Q: to ZMod Pow eq of congr
-- statement:
--   The Rankin Selberg Q construction uses the to ZMod Pow eq of congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftExistence.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftExistence.lean#L42-L63

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d0.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField Ad3 Ad3.R
open GroundTheory.Global.RationalSymbol (prime unitAt)
open GroundTheory.Automorphic.GodementSection (adeleAt)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergQ
open DirichletHecke
open _root_.GroundTheory.Global.Cyclotomic GroundTheory.LocalField.Abstract RationalSymbol

theorem GlobalTheory.CompanionTheory.RankinSelbergQ.toZModPow_eq_of_congr {N : ℕ} [NeZero N] (w : Pl) (x : Qv w) (u : ℤ_[prime w]) (n : ℤ)
    (hu : (u : ℚ_[prime w]) = padicRingEquiv w x)
    (hx : ((N : Qv w))⁻¹ * (x - n) ∈ 𝒪[Qv w]) :
    PadicInt.toZModPow (N.factorization (prime w)) u =
      ZMod.castHom (Nat.ordProj_dvd N (prime w)) _ (n : ZMod N) := by sorry
