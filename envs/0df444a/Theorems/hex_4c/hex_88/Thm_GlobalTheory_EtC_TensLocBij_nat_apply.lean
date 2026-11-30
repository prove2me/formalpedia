-- Prove2me | Theorems.hex_4c.hex_88.Thm_GlobalTheory_EtC_TensLocBij_nat_apply
-- name    : GlobalTheory.EtC.TensLocBij.nat_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:35:05.927599+00:00
-- url     : https://prove2.me/theorems/4c88c9a4-3049-5725-a9db-4015f7cf77a1
-- title:
--   Tens Loc Bij: nat apply
-- statement:
--   The Tens Loc Bij construction uses the nat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionwiseTensorPresheafLocallyBijective.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionwiseTensorPresheafLocallyBijective.lean#L104-L107

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_c5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionwiseTensorPresheafLocallyBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensLocBij
variable {R : Type} [CommRing R] (C P Q : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)) (φ : P ⟶ Q)

theorem GlobalTheory.EtC.TensLocBij.nat_apply {U V : Scheme.{0}} (g : V ⟶ U) (p : P.obj (op U)) :
    (φ.app (op V)).hom ((P.map g.op).hom p) = (Q.map g.op).hom ((φ.app (op U)).hom p) := by sorry
