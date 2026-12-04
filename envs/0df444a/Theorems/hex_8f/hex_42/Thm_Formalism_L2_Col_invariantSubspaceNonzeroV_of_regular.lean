-- Prove2me | Theorems.hex_8f.hex_42.Thm_Formalism_L2_Col_invariantSubspaceNonzeroV_of_regular
-- name    : Formalism.L2.Col.invariantSubspaceNonzeroV_of_regular
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:36:00.252324+00:00
-- url     : https://prove2.me/theorems/8f42d1f3-8c69-5fe8-99d5-0f31ea98788f
-- title:
--   Col: invariant Subspace Nonzero V of regular
-- statement:
--   The Col construction uses the invariant Subspace Nonzero V of regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L529-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L529-L532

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

theorem Formalism.L2.Col.invariantSubspaceNonzeroV_of_regular (j : ℕ) (h : RegModZV W Ch sel mu j) (Xg : Finset (G0 X.E Pr.vGs R.r → X.K))
    (P : LevFam X.E X.K R.r Pr.vGs) : InvariantSubspaceNonzeroAtLevel W Ch sel mu j Xg P := by sorry
