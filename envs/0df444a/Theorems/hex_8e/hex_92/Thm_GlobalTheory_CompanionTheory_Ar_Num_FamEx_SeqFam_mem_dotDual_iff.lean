-- Prove2me | Theorems.hex_8e.hex_92.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_mem_dotDual_iff
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.mem_dotDual_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:20:12.192406+00:00
-- url     : https://prove2.me/theorems/8e92d688-83c8-59bc-8f79-64b33399740e
-- title:
--   Seq Fam: mem dot Dual iff
-- statement:
--   The Seq Fam construction uses the mem dot Dual iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ArithVarietyModelPrimeHeight.lean#L20-L22

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_3e.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeBoundStatement
import Definitions.hex_4b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFreeStatement
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeBoundStatement
import Definitions.hex_4f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeFinalStatement
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeHeight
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.mem_dotDual_iff (R : Subalgebra o Ω) {m : ℕ} (L : AddSubgroup (Fin m → Ω)) (x : Fin m → Ω) :
    x ∈ dotDual R L ↔ ∀ l ∈ L, l ⬝ᵥ x ∈ R := by sorry
