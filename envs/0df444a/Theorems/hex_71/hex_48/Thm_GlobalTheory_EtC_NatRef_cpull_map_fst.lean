-- Prove2me | Theorems.hex_71.hex_48.Thm_GlobalTheory_EtC_NatRef_cpull_map_fst
-- name    : GlobalTheory.EtC.NatRef.cpull_map_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:09:50.577986+00:00
-- url     : https://prove2.me/theorems/71489c7c-6158-5e98-aa50-20da85f73f22
-- title:
--   Nat Ref: cpull map fst
-- statement:
--   The Nat Ref construction uses the cpull map fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNaturalExcisionBoundaryEtaleNbhd.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNaturalExcisionBoundaryEtaleNbhd.lean#L30-L45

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.NatRef
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.NatRef.cpull_map_fst {K₁ L₁ K₂ L₂ : Cx R} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂)
    (comm : φ₁ ≫ b = a ≫ φ₂) (I : Cx R) (n : ℤ) (x : CohomologyClass K₂ I n) :
    cpull (mappingCone.map φ₁ φ₂ a b comm) I (n + 1) (cpre (mappingCone.fst φ₂) I n (n + 1) (by omega) x) =
      cpre (mappingCone.fst φ₁) I n (n + 1) (by omega) (cpull a I n x) := by sorry
