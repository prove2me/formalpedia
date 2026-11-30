-- Prove2me | Theorems.hex_d5.hex_70.Thm_GlobalTheory_ScalInt_mem_unipSym_of
-- name    : GlobalTheory.ScalInt.mem_unipSym_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:12.853324+00:00
-- url     : https://prove2.me/theorems/d570b2dd-3510-50e5-9097-4da00dd8b124
-- title:
--   Scal Int: mem unip Sym of
-- statement:
--   The Scal Int construction uses the mem unip Sym of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsScalarMulIntegralOfNormalizesSymmetricLevel.lean#L67-L71

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymEdgeStableSubmoduleEqTopStatement
import Definitions.hex_b6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KerReductionLeRangeReductionOfMulEqSmulStatement
import Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsScalarMulIntegralOfNormalizesSymmetricLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.ScalInt

theorem GlobalTheory.ScalInt.mem_unipSym_of {k : Type} [CommRing k] {n ρ κ : ℕ} (g : GL (Fin n) k)
    (h1 : ∀ p q : Fin n, q.val < p.val → (g : Matrix (Fin n) (Fin n) k) p q = 0)
    (h2 : ∀ p, (g : Matrix (Fin n) (Fin n) k) p p = 1)
    (h3 : ∀ p q : Fin n, ρ ≤ p.val → p.val < ρ + κ → q.val = ρ + κ → (g : Matrix (Fin n) (Fin n) k) p q = 0) :
    g ∈ unipSym k n ρ κ := by sorry
