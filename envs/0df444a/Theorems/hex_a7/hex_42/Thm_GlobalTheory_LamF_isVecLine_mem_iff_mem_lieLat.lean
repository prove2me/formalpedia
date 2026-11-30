-- Prove2me | Theorems.hex_a7.hex_42.Thm_GlobalTheory_LamF_isVecLine_mem_iff_mem_lieLat
-- name    : GlobalTheory.LamF.isVecLine_mem_iff_mem_lieLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:14:56.903754+00:00
-- url     : https://prove2.me/theorems/a742cf15-1b2d-413c-95c4-48c299595ab9
-- title:
--   Lam F: is Vec Line mem iff mem lie Lat
-- statement:
--   The Lam F construction uses the is Vec Line mem iff mem lie Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MemLieVectorLineIdealIffMemLieLattice.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/MemLieVectorLineIdealIffMemLieLattice.lean#L14-L24

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_90.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsModelAtIntegralIffMemLieLat
import Definitions.hex_c2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MemLieVectorLineIdealIffMemLieLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
open GlobalTheory GlobalTheory.LamF

theorem GlobalTheory.LamF.isVecLine_mem_iff_mem_lieLat : ∀ (K : Type) [Field K] [NumberField K] (A : Out.PolAV (Sp (𝓞 K))) (x : KeyIn K) (φ : x.P.A.left ⟶ A.A.left) (hf : IsPolFibre (algebraMap (𝓞 K) K) A x.P φ) (i : Fin x.P.g) (ℓ : MLine K), IsVecLine A x φ i ℓ → ∀ c : K, c ∈ ℓ.I ↔ (Pi.single i c : Fin x.P.g → K) ∈ (GenFib.mk x.P φ hf x.v x.basis : GenFib A).lieLat := by sorry
