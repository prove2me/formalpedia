-- Prove2me | Theorems.hex_a0.hex_82.Thm_GlobalTheory_HilbFam_TwistSize_intVec_mem_std
-- name    : GlobalTheory.HilbFam.TwistSize.intVec_mem_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:00:05.182832+00:00
-- url     : https://prove2.me/theorems/a0825018-e3d6-51a8-9e43-43189e0a2225
-- title:
--   Twist Size: int Vec mem std
-- statement:
--   The Twist Size construction uses the int Vec mem std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHilbertLatticeContainsAndCoordinateSize.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedHilbertLatticeContainsAndCoordinateSize.lean#L21-L25

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_d4.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHilbertLatticeTwistIffLiftStatement
import Definitions.hex_fa.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastBasicPropertiesStatement
import Definitions.hex_1b.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicValuationAtLeastAtEmbeddingRingOpsStatement
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c2.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHilbertLatticeContainsAndCoordinateSize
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HilbFam GlobalTheory.HilbFam.TwistSize

theorem GlobalTheory.HilbFam.TwistSize.intVec_mem_std {F : Type} [Field F] [NumberField F] (z : Fin 2 → ℤ) :
    (fun j ↦ ((z j : ℤ) : F)) ∈ stdLat F := by sorry
