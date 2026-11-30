-- Prove2me | Theorems.hex_d3.hex_81.Thm_QEC_Distillation_KT19MagicResource_KT19PrimeQuditCSS_sum_magicRegisterKet_rankOne_eq_one
-- name    : QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS.sum_magicRegisterKet_rankOne_eq_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-09T10:49:33.288677+00:00
-- url     : https://prove2.me/theorems/d381c9ea-f3e0-4730-a404-adfb53fe3111
-- title:
--   KT19 Prime Qudit CSS: sum magic Register Ket rank One eq one
-- statement:
--   Summing all magic-register rank-one projectors gives the identity on the
--   actual finite register.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/MagicResource.lean#L745-L767
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/PrimeQuditProtocol/MagicResource.lean#L745-L767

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

theorem QEC.Distillation.KT19MagicResource.KT19PrimeQuditCSS.sum_magicRegisterKet_rankOne_eq_one :
    (∑ e : PrimeQuditRegisterLabel p Site,
        (InnerProductSpace.rankOne ℂ (magicRegisterKet p e)
          (magicRegisterKet p e)).toLinearMap) = 1 := by sorry
