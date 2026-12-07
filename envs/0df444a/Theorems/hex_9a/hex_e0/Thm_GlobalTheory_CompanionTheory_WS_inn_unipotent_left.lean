-- Prove2me | Theorems.hex_9a.hex_e0.Thm_GlobalTheory_CompanionTheory_WS_inn_unipotent_left
-- name    : GlobalTheory.CompanionTheory.WS.inn_unipotent_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:06.273556+00:00
-- url     : https://prove2.me/theorems/9ae0395f-ecb6-54de-84b4-d4b315a5c350
-- title:
--   WS: inn unipotent left
-- statement:
--   The WS construction uses the inn unipotent left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerLeftUnipotent.lean#L20-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerLeftUnipotent.lean#L20-L51

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerLeftUnipotent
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS

theorem GlobalTheory.CompanionTheory.WS.inn_unipotent_left {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (χ : AddChar F Circle) (Ψ : F × F → ℂ) (v g : GL (Fin 2) F)
    (hv : v ∈ Iwasawa.unipotent F 2) (u : Fˣ) :
    inn χ (Ψ ∘ rowAct (v * g)) u = (χ (v.val 0 1) : ℂ) * inn χ (Ψ ∘ rowAct g) u := by sorry
