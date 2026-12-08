-- Prove2me | Theorems.hex_9a.hex_c0.Thm_P2M_GlobalTheory_WittCoreLat_i__mulVec_mem_626427cad436
-- name    : P2M_GlobalTheory_WittCoreLat_i__mulVec_mem_626427cad436
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:56:53.620672+00:00
-- url     : https://prove2.me/theorems/9ac02861-4f31-5d0f-bfe3-ffb8dc95b9c5
-- title:
--   P2 M Global Theory Witt Core Lat i  mul Vec mem 626427cad436: P2 M Global Theory Witt Core Lat i  mul Vec mem 626427cad436
-- statement:
--   The P2 M Global Theory Witt Core Lat i  mul Vec mem 626427cad436 construction uses the P2 M Global Theory Witt Core Lat i  mul Vec mem 626427cad436 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittCoreEmbeddingMulVecMemLatticeOfSplits.lean#L30-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WittCoreEmbeddingMulVecMemLatticeOfSplits.lean#L30-L56

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_24.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittCoreEmbeddingMulVecMemLatticeOfSplits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.WittCoreLat
open GlobalTheory.FinPl.LatMem
variable {D : D7}

theorem P2M_GlobalTheory_WittCoreLat_i__mulVec_mem_626427cad436 {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) {L : Lat S} {L₀ : Lat S₀}
    (hL : ∀ z : Fin S.rank → D.host.E, (∀ v : GlobalTheory.FinPl.Pl D, (fun i => pairA D.host.F 0 (GlobalTheory.FinPl.LatMem.indP D.host.F (· = v)) ⊗ₜ[D.host.F] z i) ∈ latV S L (· = v)) → z ∈ L)
    (hmono : ∀ v, MonoAt d L L₀ v) : ∀ y ∈ L₀, d.i₀ *ᵥ y ∈ L := by sorry

alias «GlobalTheory».«WittCoreLat».«i₀_mulVec_mem» := P2M_GlobalTheory_WittCoreLat_i__mulVec_mem_626427cad436
