-- Prove2me | Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
-- name    : Formalism.L2.Col.IsFrameMod.sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:46:12.211725+00:00
-- url     : https://prove2.me/theorems/a05e229f-3c78-5f6d-a531-81df2e39f65e
-- title:
--   Is Frame Mod: sub
-- statement:
--   The Is Frame Mod construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L296-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecorationStabilizerTrivialUnipotent.lean#L296-L301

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
variable {O E V : Type} [CommRing O] [Field E] [Algebra O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]

theorem Formalism.L2.Col.IsFrameMod.sub {w : Ideal O} {N : Submodule O V} {n : ℕ} {be : V → Fin n → O ⧸ w}
    (hbe : IsFrameMod w N be) {x y : V} (hx : x ∈ N) (hy : y ∈ N) :
    be (x - y) = be x - be y := by sorry
