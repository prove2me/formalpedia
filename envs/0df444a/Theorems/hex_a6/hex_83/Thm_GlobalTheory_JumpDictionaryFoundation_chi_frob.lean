-- Prove2me | Theorems.hex_a6.hex_83.Thm_GlobalTheory_JumpDictionaryFoundation_chi_frob
-- name    : GlobalTheory.JumpDictionaryFoundation.chi_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:47:39.152683+00:00
-- url     : https://prove2.me/theorems/a6839157-8fe4-50ec-b63c-18d5235e1916
-- title:
--   Jump Dictionary Foundation: chi frob
-- statement:
--   The Jump Dictionary Foundation construction uses the chi frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L225-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/JumpDictCrysAtOfWeights.lean#L225-L245

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
variable (i : D.nd.Loc)

theorem GlobalTheory.JumpDictionaryFoundation.chi_frob (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ D.R.t) (w : PlE D.host) (hw : SplitOut D.nd i w)
    (B : ValuationSubring D.nd.Om) (σ : GE D.nd) (hB : IsPlaceOver (F := D.host.E) B w)
    (hσ : IsFrob (F := D.host.E) B (normV w) σ) :
    D.naut.frobEig (D.naut.lpTw (D.naut.locG (D.naut.tw (D.naut.muC i) D.naut.etaTinv) w) (blockExp D k)) =
      {D.naut.iotaQC i (iotaOQ D.nd D.naut i ((D.nd.chi i k σ : (D.nd.O i)ˣ) : D.nd.O i))} := by sorry
