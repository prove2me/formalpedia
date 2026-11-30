-- Prove2me | Theorems.hex_66.hex_a9.Thm_GlobalTheory_GroupLikeDerivation_dvd_iff_norm
-- name    : GlobalTheory.GroupLikeDerivation.dvd_iff_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:51:51.822965+00:00
-- url     : https://prove2.me/theorems/66a9b83f-f40e-554f-8fb9-8be2eeda2585
-- title:
--   Group Like Derivation: dvd iff norm
-- statement:
--   The Group Like Derivation construction uses the dvd iff norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L201-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DerivationDivisibleOfCocomm.lean#L201-L211

import Mathlib
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_IsOpenPart
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfDivisibleCharactersStatement
import Definitions.hex_83.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormSmulLeOneOfPrimitiveBoundedPowersStatement
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivationDivisibleOfCocomm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.DIV.Cons (intO)
open TensorProduct Coalgebra WithConv
open GlobalTheory GlobalTheory.GroupLikeDerivation

theorem GlobalTheory.GroupLikeDerivation.dvd_iff_norm {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    {q : ↥(intO C)} (hq : q ≠ 0) (x : ↥(intO C)) : q ∣ x ↔ ‖(q : C)⁻¹ * (x : C)‖ ≤ 1 := by sorry
