-- Prove2me | Theorems.hex_85.hex_50.Thm_QCatCVQC_lemma_7
-- name    : QCatCVQC.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:04.989989+00:00
-- url     : https://prove2.me/theorems/85508534-0b15-5835-af29-fb196be0316b
-- title:
--   Lemma 7 — simulation on encoded inputs
-- statement:
--   Let $B_t$ be the compiled logical block of an original gate $U_t$: $U_t\otimes I_2$ for a real gate and $C_H\cdot C_Z$ for a $T$ gate. For every state $|\alpha\rangle$ of the work register,
--
--   $$B_t(|\alpha\rangle\otimes|{-Y}\rangle)=U_t|\alpha\rangle\otimes|{-Y}\rangle.$$
--
--   Differences from the source:
--   - encoding: gates of the complex verifier → CNOT gates have distinct control and target (CGate.Valid); reason: well-formedness of a circuit
--   - encoding: the logical block B_t → the compiled circuit of the one-gate list [U_t]; reason: compiling a T gate gives C_Z then C_H, whose product is C_H·C_Z
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 72 (PDF 75), Lemma 7

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 7 (Simulation on encoded inputs)** (arXiv:2602.09282v2, p. 72, PDF 75). Let `B_t` be the
compiled logical block of an original gate `U_t` (`U_t ⊗ I₂` for a real gate, `C_H · C_Z` for a `T`
gate). For every state `|α⟩` of the work register, `B_t(|α⟩ ⊗ |−Y⟩) = U_t|α⟩ ⊗ |−Y⟩`. -/
theorem lemma_7 {w : ℕ} (g : CGate w) (hg : g.Valid) (α : Bits w → ℂ) :
    rcircMat (le_refl (w + 1)) (compileC [g]) *ᵥ withAnc α minusY =
      withAnc (g.mat (le_refl w) *ᵥ α) minusY := by sorry

end QCatCVQC
