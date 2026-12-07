-- Prove2me | Theorems.hex_5a.hex_a9.Thm_GlobalTheory_CompanionTheory_WS_DenInt_isCompact_ord_between
-- name    : GlobalTheory.CompanionTheory.WS.DenInt.isCompact_ord_between
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:04.374483+00:00
-- url     : https://prove2.me/theorems/5aa99684-ce35-5fe6-bb1e-2a0cd7e797b1
-- title:
--   Den Int: is Compact ord between
-- statement:
--   The Den Int construction uses the is Compact ord between property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L156-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableSplitWhittakerDensity.lean#L156-L174

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_34.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSplitWhittakerDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.DenInt
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WS.DenInt.isCompact_ord_between (a b : ℤ) : IsCompact {u : Fˣ | a ≤ ord (u : F) ∧ ord (u : F) ≤ b} := by sorry
