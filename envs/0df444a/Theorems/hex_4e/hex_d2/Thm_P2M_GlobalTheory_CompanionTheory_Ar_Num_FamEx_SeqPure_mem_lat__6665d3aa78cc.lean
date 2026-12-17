-- Prove2me | Theorems.hex_4e.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_mem_lat__6665d3aa78cc
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_mem_lat__6665d3aa78cc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:48:26.613077+00:00
-- url     : https://prove2.me/theorems/4ed2426f-57bf-5a50-a0c6-bd1aed111b14
-- title:
--   P2 M Global Theory Companion Theory Ar Num Fam Ex Seq Pure mem lat  6665d3aa78cc: P2 M Global Theory Companion Theory Ar Num Fam Ex Seq Pure mem lat  6665d3aa78cc
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num Fam Ex Seq Pure mem lat  6665d3aa78cc construction uses the P2 M Global Theory Companion Theory Ar Num Fam Ex Seq Pure mem lat  6665d3aa78cc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeChartDualRankBound.lean#L95-L98

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_af.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateChartDualActionStatement
import Definitions.hex_9f.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeCmTypeWeight
import Definitions.hex_68.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeChartDualRankBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqPure
open Module GlobalTheory.CompanionTheory.Ar.HT GlobalTheory.CompanionTheory.Ar.Flat
variable {o Ω Li : Type} [CommRing o] [Field Ω] [Algebra o Ω] {R : Subalgebra o Ω}
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {p Rr N : ℕ} [AddCommGroup Li] [Module Ω Li]
  (D : HTChart R Ω c p Rr N (Module.Dual Ω Li)) (ρ : 𝓞 E →+* Module.End Ω Li)

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_mem_lat__6665d3aa78cc {V : Submodule Ω Li} {e : Li} :
    e ∈ HTL.latOn D V 1 (algebraMap R Ω).range ↔ e ∈ V ∧ ∀ u ∈ D.om', u e ∈ R := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«FamEx».«SeqPure».«mem_lat'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqPure_mem_lat__6665d3aa78cc
