-- Prove2me | Theorems.hex_94.hex_f5.Thm_Formalism_L2_Col_isUpperUni_of_mem_uniUT
-- name    : Formalism.L2.Col.isUpperUni_of_mem_uniUT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T06:46:01.284878+00:00
-- url     : https://prove2.me/theorems/94f52ded-2c53-5125-a583-1aea17bcc5ff
-- title:
--   Col: is Upper Uni of mem uni UT
-- statement:
--   The Col construction uses the is Upper Uni of mem uni UT property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L649-L653
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L649-L653

import Mathlib
import Definitions.hex_f1.hex_15.Def_Formalism_GL3MeanSquares_RationalMatrixPrimeOrderBound
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_24.hex_f8.Def_Formalism_HermitianLattices_HermitianLatticesProofs_AutFinite
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module
open NumberField IsDedekindDomain

theorem Formalism.L2.Col.isUpperUni_of_mem_uniUT {κ : Type} [CommRing κ] {n a : ℕ} {bl : List ℕ} (hn : n ≤ a)
    {M : GL (Fin n) κ} (hM : M ∈ uniUT n κ a bl) :
    IsUpperUni (M : Matrix (Fin n) (Fin n) κ) := by sorry
