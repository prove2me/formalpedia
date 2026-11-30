-- Prove2me | Theorems.hex_78.hex_d5.Thm_GlobalTheory_EtC_TensQis_lof_shift
-- name    : GlobalTheory.EtC.TensQis.lof_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:59:41.000997+00:00
-- url     : https://prove2.me/theorems/78d5c479-de90-5d1b-9ebe-5c84a2f56042
-- title:
--   Tens Qis: lof shift
-- statement:
--   The Tens Qis construction uses the lof shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFlatComplexPreservesQuasiIso.lean#L169-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorFlatComplexPreservesQuasiIso.lean#L169-L177

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_d7.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIso
import Definitions.hex_c1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplexStatement
import Definitions.hex_2f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatComplexPreservesQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.TensQis
open scoped DirectSum TensorProduct
variable {R : Type} [CommRing R] {I I' J T T' : Cx R}

theorem GlobalTheory.EtC.TensQis.lof_shift (f : I ⟶ I') (U : Scheme.{0}) (w : ℤ) [DecidableEq {p : ℤ × ℤ // p.1 + p.2 = w}] (s t : ℤ) (hp : s + t = w)
    (s'' : ℤ) (e : s'' = s) (h : s'' + t = w) (h' : s + 1 + -1 = s'') (y : Sec (I.X (s + 1)) U) (b : Sec (J.X t) U) :
    DirectSum.lof (ULift.{1} R) {p : ℤ × ℤ // p.1 + p.2 = w}
        (fun q => Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(s'', t), h⟩
        (Sec.map ((mappingCone.inl f).v (s + 1) s'' h') y ⊗ₜ b) =
      DirectSum.lof (ULift.{1} R) {p : ℤ × ℤ // p.1 + p.2 = w}
        (fun q => Sec ((mappingCone f).X q.1.1) U ⊗[ULift.{1} R] Sec (J.X q.1.2) U) ⟨(s, t), hp⟩
        (Sec.map ((mappingCone.inl f).v (s + 1) s (by omega)) y ⊗ₜ b) := by sorry
