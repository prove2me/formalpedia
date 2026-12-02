-- Prove2me | Theorems.hex_d3.hex_c9.Thm_GlobalTheory_EtC_excision_boundary_natural_refine
-- name    : GlobalTheory.EtC.excision_boundary_natural_refine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:09:39.304711+00:00
-- url     : https://prove2.me/theorems/d3c98647-c373-5a67-baf8-2ad7cde7335f
-- title:
--   Et C: excision boundary natural refine
-- statement:
--   The Et C construction uses the excision boundary natural refine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNaturalExcisionBoundaryEtaleNbhd.lean#L105-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNaturalExcisionBoundaryEtaleNbhd.lean#L105-L125

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_e0.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeSeqExact
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijective
import Definitions.hex_c1.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayMapCompAlgebraMap
import Definitions.hex_6a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExcisionConeMapQuasiIsoStatement
import Definitions.hex_fa.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalExcisionBoundaryEtaleNbhd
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
open GlobalTheory GlobalTheory.EtC
open NatRef

theorem GlobalTheory.EtC.excision_boundary_natural_refine : ∀ (q : ℕ) (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] (f : A), IsExcisionNbhd A A' f → ∀ (n i : ℤ), ∃ δ : Ht q (sp (Localization.Away (algebraMap A A' f))) n i →+ Ht q (sp A) (n + 1) i, Function.Exact δ (fun x : Ht q (sp A) (n + 1) i => (pull _ (spMap (algebraMap A (Localization.Away f))) _ _ x, pull _ (spMap (algebraMap A A')) _ _ x)) ∧ ∀ (A₂ : Type) [CommRing A₂] [Algebra A A₂] [Algebra A' A₂] [IsScalarTower A A' A₂], IsExcisionNbhd A A₂ f → ∀ (φ : Localization.Away (algebraMap A A' f) →+* Localization.Away (algebraMap A A₂ f)), φ.comp (algebraMap A' _) = (algebraMap A₂ _).comp (algebraMap A' A₂) → ∀ (w : Ht q (sp (Localization.Away (algebraMap A A' f))) n i) (b : Ht q (sp (Localization.Away f)) n i), pull _ (spMap φ) _ _ w = pull _ (spMap (Localization.awayMap (algebraMap A A₂) f)) _ _ b → δ w = 0 := by sorry
