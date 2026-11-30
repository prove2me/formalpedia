-- Prove2me | Theorems.hex_67.hex_2f.Thm_GlobalTheory_EtC_TensUniv_eq_of_lift
-- name    : GlobalTheory.EtC.TensUniv.eq_of_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:46:28.153672+00:00
-- url     : https://prove2.me/theorems/672f514b-217b-50fc-b99b-e3b3a1d04663
-- title:
--   Tens Univ: eq of lift
-- statement:
--   The Tens Univ construction uses the eq of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTensorUniversalProperty.lean#L85-L93

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlue
import Definitions.hex_dd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafComplexPairingTensorUniversalPropertyStatement
import Definitions.hex_96.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTensorUniversalProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped DirectSum TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensUniv
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.TensUniv.eq_of_lift {I J K : Cx R} {τ : Pair I J K} (hτ : τ.IsTensor) {w : ℤ} {M : Shv R}
    (c c' : ∀ U : Scheme.{0}, Sec (K.X w) U → Sec M U)
    (hc : ∀ (V U : Scheme.{0}) (g : V ⟶ U) y, Sec.res g (c U y) = c V (Sec.res g y))
    (hc' : ∀ (V U : Scheme.{0}) (g : V ⟶ U) y, Sec.res g (c' U y) = c' V (Sec.res g y))
    (h : ∀ V x, c V (τ.lift V w x) = c' V (τ.lift V w x)) (U : Scheme.{0}) (y : Sec (K.X w) U) :
    c U y = c' U y := by sorry
