-- Prove2me | Theorems.hex_71.hex_25.Thm_GlobalTheory_T_gram_diagonal_signature_traceless_basis
-- name    : GlobalTheory.T.gram_diagonal_signature_traceless_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:07:25.045131+00:00
-- url     : https://prove2.me/theorems/71252d05-abcf-5611-82d7-f7848b4efbf8
-- title:
--   T: gram diagonal signature traceless basis
-- statement:
--   The T construction uses the gram diagonal signature traceless basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDiagonalSignatureTracelessBasisStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDiagonalSignatureTracelessBasisStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasis
import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ec.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianVolumeLieBasis
import Definitions.hex_10.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDiagonalSignatureTracelessBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_diagonal_signature_traceless_basis : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (Ψ : Finset (E →+* ℂ)) (x : ReciprocityTheory.ChartRestriction.G.FD.Frame Ψ r) (p0 : Ψ → ℕ) (e : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) E), 2 ≤ r → G.det ≠ 0 → (∀ τ : Ψ, ReciprocityTheory.ChartRestriction.G.FD.gram τ.1 G (ReciprocityTheory.ChartRestriction.G.FD.mat x τ) = Matrix.diagonal fun a : Fin r => ((ReciprocityTheory.ChartRestriction.G.FD.sgn (p0 τ) (a : ℕ) : ℝ) : ℂ)) → (∀ i, (e i).trace = 0 ∧ ∀ u w, ReciprocityTheory.ChartRestriction.G.FD.herm G (e i *ᵥ u) w + ReciprocityTheory.ChartRestriction.G.FD.herm G u (e i *ᵥ w) = 0) → LinearIndependent (maximalRealSubfield E) e → GlobalTheory.SUVol.riemLie Ψ G x = ENNReal.ofReal (Real.sqrt ‖∏ τ : Ψ, τ.1 (Matrix.of fun i j => Matrix.trace (e i * e j)).det‖) • GlobalTheory.SUVol.formLie Ψ e := by sorry
