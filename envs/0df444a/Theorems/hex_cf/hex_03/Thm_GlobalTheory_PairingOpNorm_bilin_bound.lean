-- Prove2me | Theorems.hex_cf.hex_03.Thm_GlobalTheory_PairingOpNorm_bilin_bound
-- name    : GlobalTheory.PairingOpNorm.bilin_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:31:54.201636+00:00
-- url     : https://prove2.me/theorems/cf0337d9-8f08-58c9-9781-5fb5447c25e4
-- title:
--   Pairing Op Norm: bilin bound
-- statement:
--   The Pairing Op Norm construction uses the bilin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpNormAtPairingSqLeOfValueBound.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OpNormAtPairingSqLeOfValueBound.lean#L27-L51

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormAtPairingSqLeOfValueBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.PairingOpNorm
open Matrix

theorem GlobalTheory.PairingOpNorm.bilin_bound {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (c n : ℕ)
    (X : Matrix (Fin c) (Fin c) ℂ) (X0 : Matrix (Fin n) (Fin n) ℂ) (S : Matrix (Fin n) (Fin c) ℂ)
    (v : InfinitePlace K) (C : ℝ)
    (h : ∀ (y : Fin c → K) (F : Fin n → K), ‖(fun j => v.embedding (F j)) ⬝ᵥ (S *ᵥ fun i => v.embedding (y i))‖ ≤
      C * Formalism.HermitianLatticesTheory.cnorm (X0⁻¹ *ᵥ fun j => v.embedding (F j)) * Formalism.HermitianLatticesTheory.cnorm (X⁻¹ *ᵥ fun i => v.embedding (y i)))
    (u : Fin n → ℂ) (z : Fin c → ℂ) :
    ‖u ⬝ᵥ (S *ᵥ z)‖ ≤ C * Formalism.HermitianLatticesTheory.cnorm (X0⁻¹ *ᵥ u) * Formalism.HermitianLatticesTheory.cnorm (X⁻¹ *ᵥ z) := by sorry
