-- Prove2me | Theorems.hex_5a.hex_a4.Thm_P2M_GlobalTheory_T_levi_normalizes_unipotent__c5e66b04829d
-- name    : P2M_GlobalTheory_T_levi_normalizes_unipotent__c5e66b04829d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:04.989957+00:00
-- url     : https://prove2.me/theorems/5aa494a5-12f8-5a88-a50b-4ed5ddd5af64
-- title:
--   P2 M Global Theory T levi normalizes unipotent  c5e66b04829d: P2 M Global Theory T levi normalizes unipotent  c5e66b04829d
-- statement:
--   The P2 M Global Theory T levi normalizes unipotent  c5e66b04829d construction uses the P2 M Global Theory T levi normalizes unipotent  c5e66b04829d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentAltBis.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviNormalizesUnipotentAltBis.lean#L14-L15

import Mathlib
import Definitions.hex_03.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalisesUnip
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_5f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_levi_normalizes_unipotent__c5e66b04829d : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n n₁ : ℕ) (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁) (t : (AE F E)ˣ) (m : UA σ Y.J), IsLevi (W₁ := Y₁) H t 1 m → ∀ u ∈ unip σ Y H, m * u * m⁻¹ ∈ unip σ Y H ∧ m⁻¹ * u * m ∈ unip σ Y H := by sorry

alias «GlobalTheory».«T».«levi_normalizes_unipotent'» := P2M_GlobalTheory_T_levi_normalizes_unipotent__c5e66b04829d
