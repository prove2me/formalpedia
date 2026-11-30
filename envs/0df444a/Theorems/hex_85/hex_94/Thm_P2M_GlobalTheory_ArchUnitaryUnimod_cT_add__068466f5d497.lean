-- Prove2me | Theorems.hex_85.hex_94.Thm_P2M_GlobalTheory_ArchUnitaryUnimod_cT_add__068466f5d497
-- name    : P2M_GlobalTheory_ArchUnitaryUnimod_cT_add__068466f5d497
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:10:00.546579+00:00
-- url     : https://prove2.me/theorems/85948858-dd02-55e5-b73d-4585505b1e74
-- title:
--   P2 M Global Theory Arch Unitary Unimod c T add  068466f5d497: P2 M Global Theory Arch Unitary Unimod c T add  068466f5d497
-- statement:
--   The P2 M Global Theory Arch Unitary Unimod c T add  068466f5d497 construction uses the P2 M Global Theory Arch Unitary Unimod c T add  068466f5d497 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L27-L30

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
variable {A : Type} [CommRing A] {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k] {σ : A →+* A} {J : Matrix n n A}
  {B : Matrix n m A} {C : Matrix m n A} {X : Matrix n k A} {Y : Matrix k n A}
omit [Fintype n] [DecidableEq n]

theorem P2M_GlobalTheory_ArchUnitaryUnimod_cT_add__068466f5d497 (P Q : Matrix n n A) : cT σ (P + Q) = cT σ P + cT σ Q := by sorry

alias «GlobalTheory».«ArchUnitaryUnimod».«cT_add'» := P2M_GlobalTheory_ArchUnitaryUnimod_cT_add__068466f5d497
