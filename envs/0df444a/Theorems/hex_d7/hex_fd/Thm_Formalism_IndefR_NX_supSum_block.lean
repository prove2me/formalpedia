-- Prove2me | Theorems.hex_d7.hex_fd.Thm_Formalism_IndefR_NX_supSum_block
-- name    : Formalism.IndefR.NX.supSum_block
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:29:18.968884+00:00
-- url     : https://prove2.me/theorems/d7fdb13b-a1fa-5aa0-806b-38f5b88f09a3
-- title:
--   NX: sup Sum block
-- statement:
--   The NX construction uses the sup Sum block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L118-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L118-L145

import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX

theorem Formalism.IndefR.NX.supSum_block {R : Type} [CommRing R] {r n : ℕ} (h : r ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Formalism.L2.NX.supSum r (M.submatrix (Fin.castLE h) (Fin.castLE h)) =
      Formalism.L2.Col.supSum r (Finset.range (r - 1)) M := by sorry
