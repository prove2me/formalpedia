-- Prove2me | Theorems.hex_aa.hex_b5.Thm_GlobalTheory_colRoots_exists_primitiveRoots
-- name    : GlobalTheory.colRoots_exists_primitiveRoots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:17.952222+00:00
-- url     : https://prove2.me/theorems/aab514f5-f112-5c20-a595-7f01cfd4c365
-- title:
--   Global Theory: col Roots exists primitive Roots
-- statement:
--   The Global Theory construction uses the col Roots exists primitive Roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ColRootsExistsPrimitiveRoots.lean#L17-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ColRootsExistsPrimitiveRoots.lean#L17-L39

import Mathlib
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_d7.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfAddCharNeOne
import Definitions.hex_fb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsPrimitiveRootOfInjectiveCharacter
import Definitions.hex_e1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ColRootsExistsPrimitiveRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Col NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.colRoots_exists_primitiveRoots (X : Fields) (Pr : Primes X) (m : ℕ) (Ch : Chars X Pr m)
    (hf : 0 < X.f) (hP : Pr.Ok) (hC : Ch.Ok) (i : Fin 2) :
    (∃ ζ : X.K, IsPrimitiveRoot ζ (Pr.g i)) ∧ ∃ ζ : X.K, IsPrimitiveRoot ζ (Pr.g i - 1) := by sorry
