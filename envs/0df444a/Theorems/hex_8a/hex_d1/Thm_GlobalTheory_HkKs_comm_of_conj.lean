-- Prove2me | Theorems.hex_8a.hex_d1.Thm_GlobalTheory_HkKs_comm_of_conj
-- name    : GlobalTheory.HkKs.comm_of_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:26:59.140481+00:00
-- url     : https://prove2.me/theorems/8ad16286-d4d9-5f37-bea7-daffb8ad52ac
-- title:
--   Hk Ks: comm of conj
-- statement:
--   The Hk Ks construction uses the comm of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeOperatorsRationalFormsCommute.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HeckeOperatorsRationalFormsCommute.lean#L12-L27

import Definitions.hex_2e.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorBaseChangeForms
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_b4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeOperatorsRationalFormsCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial GlobalTheory.LiftLeaf GlobalTheory.SupLaw Formalism.IndefR.NX
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HkKs

theorem GlobalTheory.HkKs.comm_of_conj {K F V : Type} [Field K] [AddCommGroup F] [Module K F] [AddCommGroup V] [Module K V]
    (e : F ≃ₗ[K] V) (A B : Module.End K F) (A' B' : Module.End K V) (a c : K) (ha : a ≠ 0) (hc : c ≠ 0)
    (hA : ∀ x, e (A x) = a • A' (e x)) (hB : ∀ x, e (B x) = c • B' (e x)) (h : A * B = B * A) :
    A' * B' = B' * A' := by sorry
