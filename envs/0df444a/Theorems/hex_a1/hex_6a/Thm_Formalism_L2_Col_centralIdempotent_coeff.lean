-- Prove2me | Theorems.hex_a1.hex_6a.Thm_Formalism_L2_Col_centralIdempotent_coeff
-- name    : Formalism.L2.Col.centralIdempotent_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:52:04.562137+00:00
-- url     : https://prove2.me/theorems/a16ae183-6f96-5d83-aba0-b467ceffaf5b
-- title:
--   Col: central Idempotent coeff
-- statement:
--   The Col construction uses the central Idempotent coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L22-L27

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
variable {K : Type} [Field K] {A : Type} [Group A] {M : Type} [Group M] [Fintype M]
open Classical

theorem Formalism.L2.Col.centralIdempotent_coeff (j : M →* A) (ε : M →* Kˣ) (u : A) :
    (v0eZ j ε).coeff u = ∑ ζ : M, if j ζ = u then (Fintype.card M : K)⁻¹ * (((ε ζ)⁻¹ : Kˣ) : K) else 0 := by sorry
