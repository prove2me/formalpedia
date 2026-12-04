-- Prove2me | Theorems.hex_92.hex_a1.Thm_Formalism_L2_Col_levelCharacter_permutation_eq_one
-- name    : Formalism.L2.Col.levelCharacter_permutation_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:15.150873+00:00
-- url     : https://prove2.me/theorems/92a1b2b7-7c31-5d77-bf20-7615020dd465
-- title:
--   Col: level Character permutation eq one
-- statement:
--   The Col construction uses the level Character permutation eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L805-L817
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L805-L817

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

theorem Formalism.L2.Col.levelCharacter_permutation_eq_one {κ K : Type} [CommRing κ] [Field K] {n r : ℕ} (bl : List ℕ) (χ : ℕ → κˣ →* Kˣ)
    (s : Equiv.Perm (Fin n)) (hfix : ∀ b : Fin n, b.val < r → s b = b)
    (hco : ∀ b : Fin n, coarse r bl (s b).val = coarse r bl b.val) (hχ : ∀ (c : ℕ) (ε : ℤˣ), χ c (sgnU κ ε) = 1) :
    (⟨HK n κ r bl, lamK χ n r bl⟩ : Lev κ K n).ev (permGL κ s) = 1 := by sorry
