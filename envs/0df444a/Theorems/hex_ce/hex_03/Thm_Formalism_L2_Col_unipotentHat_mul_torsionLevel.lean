-- Prove2me | Theorems.hex_ce.hex_03.Thm_Formalism_L2_Col_unipotentHat_mul_torsionLevel
-- name    : Formalism.L2.Col.unipotentHat_mul_torsionLevel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:51:51.206705+00:00
-- url     : https://prove2.me/theorems/ce0395be-8c10-5a01-95df-2e5e7c6ded54
-- title:
--   Col: unipotent Hat mul torsion Level
-- statement:
--   The Col construction uses the unipotent Hat mul torsion Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L719-L736
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L719-L736

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
open Classical

theorem Formalism.L2.Col.unipotentHat_mul_torsionLevel {n : ℕ} (h : R.r ≤ n) (ζ : NumberField.Units.torsion X.E) :
    unipotentGroupBlockEmbedding Pr sel mu h (v0Z Pr.vGs R.r ζ) * v0kG n (rowSG Pr sel mu) Pr.vGs R.r ζ = v0kG n (rowSG Pr sel mu) ∅ 0 ζ := by sorry
