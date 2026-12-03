-- Prove2me | Theorems.hex_7e.hex_c9.Thm_Formalism_L2_Col_isNilpotent_of_mem_HX_zero
-- name    : Formalism.L2.Col.isNilpotent_of_mem_HX_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:04.007805+00:00
-- url     : https://prove2.me/theorems/7ec92c2b-efdd-535e-b807-350624bc4d91
-- title:
--   Col: is Nilpotent of mem HX zero
-- statement:
--   The Col construction uses the is Nilpotent of mem HX zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L655-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L655-L658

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

theorem Formalism.L2.Col.isNilpotent_of_mem_HX_zero {κ : Type} [CommRing κ] {n k t : ℕ} (hn : n ≤ k)
    {M : GL (Fin n) κ} (hM : M ∈ HX κ n k t 0) :
    IsNilpotent ((M : Matrix (Fin n) (Fin n) κ) - 1) := by sorry
