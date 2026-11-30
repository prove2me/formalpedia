-- Prove2me | Theorems.hex_7e.hex_02.Thm_GlobalTheory_IotaDet_eigen_all
-- name    : GlobalTheory.IotaDet.eigen_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:43:03.210239+00:00
-- url     : https://prove2.me/theorems/7e02631c-ba66-55ae-88f2-b320b4549542
-- title:
--   Iota Det: eigen all
-- statement:
--   The Iota Det construction uses the eigen all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L441-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TiltLatticeBoundSecond.lean#L441-L452

import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_14.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemRange
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLatticeBoundSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open WittVector Ideal Matrix GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
open GlobalTheory GlobalTheory.IotaDet

theorem GlobalTheory.IotaDet.eigen_all {R C Λ : Type} [CommRing R] [Field C] [Algebra R C] [CommRing Λ] [Algebra R Λ]
    {h : ℕ} (hinj : Function.Injective (algebraMap R C)) (a : Λ)
    (ha : ∀ b : Λ, ∃ m : R, m ≠ 0 ∧ ∃ Q : Polynomial R, m • b = Polynomial.aeval a Q)
    (ρ : Λ →ₐ[R] Matrix (Fin h) (Fin h) C) (t : Λ →ₐ[R] C) (u : Fin h → C)
    (hu : Matrix.toLin' (ρ a) u = t a • u) (b : Λ) : Matrix.toLin' (ρ b) u = t b • u := by sorry
