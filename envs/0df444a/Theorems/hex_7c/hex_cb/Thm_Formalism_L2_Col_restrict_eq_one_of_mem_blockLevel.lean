-- Prove2me | Theorems.hex_7c.hex_cb.Thm_Formalism_L2_Col_restrict_eq_one_of_mem_blockLevel
-- name    : Formalism.L2.Col.restrict_eq_one_of_mem_blockLevel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:17.801049+00:00
-- url     : https://prove2.me/theorems/7ccb1b64-e483-5f9f-8988-46fc573cc2d2
-- title:
--   Col: restrict eq one of mem block Level
-- statement:
--   The Col construction uses the restrict eq one of mem block Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L861-L869
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L861-L869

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

theorem Formalism.L2.Col.restrict_eq_one_of_mem_blockLevel {κ : Type} [CommRing κ] {n r : ℕ} (hrn : r ≤ n) (bl : List ℕ) {M : GL (Fin n) κ} (hM : M ∈ HK n κ r bl) :
    restr hrn (M : Matrix (Fin n) (Fin n) κ) = 1 := by sorry
