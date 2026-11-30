-- Prove2me | Theorems.hex_8a.hex_06.Thm_Formalism_IndefR_NX_lamGen_val
-- name    : Formalism.IndefR.NX.lamGen_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:29:18.911946+00:00
-- url     : https://prove2.me/theorems/8a066807-26e3-548e-95bc-723c6d90b557
-- title:
--   NX: lam Gen val
-- statement:
--   The NX construction uses the lam Gen val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L172-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L172-L178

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
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => NumberField.maximalRealSubfield L
variable {F : Type} [CommRing F]

theorem Formalism.IndefR.NX.lamGen_val {κ K : Type} [CommRing κ] [Field K] {m r : ℕ} (ψ : AddChar κ K) (ξ : κˣ →* Kˣ) (S : Finset ℕ)
    (M : uniUT m κ r [m - r]) :
    ((lamGen ψ (fun _ => ξ) m r [m - r] S M : Kˣ) : K) =
      ψ (Formalism.L2.Col.supSum r S (M.1 : Matrix (Fin m) (Fin m) κ)) *
        ((ξ (blkDet m κ (coarse r [m - r]) 1 (Subgroup.inclusion (uniUT_le_blockUT m κ r [m - r]) M)) : Kˣ) : K) := by sorry
