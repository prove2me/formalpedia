-- Prove2me | Theorems.hex_4b.hex_68.Thm_P2M_GlobalTheory_IwaPlace_SdComap_exists_nat_mul_isIntegral__c820bde8f4e5
-- name    : P2M_GlobalTheory_IwaPlace_SdComap_exists_nat_mul_isIntegral__c820bde8f4e5
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:11:54.515603+00:00
-- url     : https://prove2.me/theorems/4b6818dd-1076-5582-992a-607a82124f20
-- title:
--   P2 M Global Theory Iwa Place Sd Comap exists nat mul is Integral  c820bde8f4e5: P2 M Global Theory Iwa Place Sd Comap exists nat mul is Integral  c820bde8f4e5
-- statement:
--   The P2 M Global Theory Iwa Place Sd Comap exists nat mul is Integral  c820bde8f4e5 construction uses the P2 M Global Theory Iwa Place Sd Comap exists nat mul is Integral  c820bde8f4e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualLatticeAtPlaceComapUnitarySupported.lean#L16-L27

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_44.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceComapUnitarySupported
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.SdComap
set_option synthInstance.maxHeartbeats 400000
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_SdComap_exists_nat_mul_isIntegral__c820bde8f4e5 (e : D.host.E) : ∃ n : ℕ, 0 < n ∧ IsIntegral ℤ ((n : D.host.E) * e) := by sorry

alias «GlobalTheory».«IwaPlace».«SdComap».«exists_nat_mul_isIntegral'» := P2M_GlobalTheory_IwaPlace_SdComap_exists_nat_mul_isIntegral__c820bde8f4e5
