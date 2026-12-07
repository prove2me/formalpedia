-- Prove2me | Theorems.hex_66.hex_c7.Thm_GlobalTheory_CompanionTheory_SplitPrime_local_L_factor_split_place
-- name    : GlobalTheory.CompanionTheory.SplitPrime.local_L_factor_split_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:42.504156+00:00
-- url     : https://prove2.me/theorems/66c78d1a-062a-5da9-b25c-2b5ef35d5504
-- title:
--   Split Prime: local L factor split place
-- statement:
--   The Split Prime construction uses the local L factor split place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorSplitPlace.lean#L114-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalLFactorSplitPlace.lean#L114-L128

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_2d.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBCBaseChange
import Definitions.hex_92.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnramifiedCharCompUnitsMap
import Definitions.hex_40.hex_38.Def_GroundTheory_GlobalFields_CompletionAtPlace_Degree
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_8e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitPrime
variable {K : Type} [Field K] [NumberField K]
open GlobalTheory.CompanionTheory.SphTheta
variable (v : Pl) (w : PlK K) [hw : w.asIdeal.LiesOver v.asIdeal]

theorem GlobalTheory.CompanionTheory.SplitPrime.local_L_factor_split_place (D : Dat) (DK : DatK K) (hBC : IsBC D DK) (hv : v ∉ D.bad)
    (hd : Module.finrank (Qv v) (Kv K w) = 1) (he : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1)
    (hf : w.asIdeal.inertiaDeg (𝓞 ℚ) = 1) {C : (Kv K w)ˣ →* ℂˣ} (hC : IsUnramifiedChar C) (s : ℂ) :
    lf3 (DK.ν w) C s = ∏ i : Fin 3,
      (1 - ((![D.ν v (unifUnit (Qv v)), 1, (D.ν v (unifUnit (Qv v)))⁻¹] : Fin 3 → ℂˣ) i : ℂ) *
        ((C (iota v w (unifUnit (Qv v))) : ℂˣ) : ℂ) * (residueCard (Qv v) : ℂ) ^ (-s))⁻¹ := by sorry
