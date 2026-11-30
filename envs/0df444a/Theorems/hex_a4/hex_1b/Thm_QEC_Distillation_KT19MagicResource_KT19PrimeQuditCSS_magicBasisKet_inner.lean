-- Prove2me | Theorems.hex_a4.hex_1b.Thm_QEC_Distillation_KT19MagicResource_KT19PrimeQuditCSS_magicBasisKet_inner
-- name    : QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS.magicBasisKet_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T10:49:21.180074+00:00
-- url     : https://prove2.me/theorems/a41b8375-74fc-41d5-9f0b-edb7c2ccd0dd
-- title:
--   KT19 Prime Qudit CSS: magic Basis Ket inner
-- statement:
--   The magic basis is orthonormal.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/MagicResource.lean#L142-L171
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/MagicResource.lean#L142-L171

import Definitions.hex_71.hex_4e.Def_QEC_Distillation_PrimeQuditProtocol_CubicCSS
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Definitions.hex_c3.hex_aa.Def_QEC_Distillation_PrimeQuditProtocol_MagicResource
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.KT19MagicResource
open Semantics
open QEC.Distillation.KT19PrimeQuditCSS
open scoped BigOperators
open QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS
universe u v w
variable (p : Nat) [NeZero p]
variable {Site : Type u} [Fintype Site]
attribute [local instance] QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS._p2m_local_instance_d135975d44_41
attribute [local instance] QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS.primeQuditRegisterLabelFintypeLocal

theorem QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS.magicBasisKet_inner (a b : ZMod p) :
    inner ℂ (magicBasisKet p a) (magicBasisKet p b) = if a = b then 1 else 0 := by sorry
