-- Prove2me | Theorems.hex_68.hex_7c.Thm_GlobalTheory_HilbFam_isIntegral_coord_of_isIntegral
-- name    : GlobalTheory.HilbFam.isIntegral_coord_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:59:49.585598+00:00
-- url     : https://prove2.me/theorems/687c4663-2f41-5e4a-8960-266e98739fe8
-- title:
--   Hilb Fam: is Integral coord of is Integral
-- statement:
--   The Hilb Fam construction uses the is Integral coord of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralDiscMulCoordsOfCmFieldIntegral.lean#L18-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralDiscMulCoordsOfCmFieldIntegral.lean#L18-L52

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_7d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralDiscMulCoordsOfCmFieldIntegral
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
open GlobalTheory.LatVal (Sz)
open GlobalTheory.LatJet (EisExp IsEis FR)
open IsDedekindDomain
open GlobalTheory.CMVal (OF Af lattice IsBaseCond IsFinSetSplitPlacesCoprimeConductor condQ hatO)
open GlobalTheory.LatVal (OneOver)
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (a0)
open GlobalTheory GlobalTheory.HilbFam

theorem GlobalTheory.HilbFam.isIntegral_coord_of_isIntegral (E : Type) [Field E] [NumberField E] [IsCMField E] (θ : E) (D : ℕ)
    (x : Fin 2 → FR E) (_hD : 0 < D) (hθ : IsIntegral ℤ θ)
    (hr : (θ - IsCMField.complexConj E θ) ^ 2 = -(D : E))
    (hu : IsIntegral ℤ ((x 0 : E) * θ + (x 1 : E))) (j : Fin 2) :
    IsIntegral ℤ ((D : FR E) * x j ^ 2) ∧ IsIntegral ℤ ((D : FR E) * x j) := by sorry
