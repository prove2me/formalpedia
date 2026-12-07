-- Prove2me | Theorems.hex_70.hex_f3.Thm_P2M_GlobalTheory_IwaPlace_DualIso_smul_mul_smul_one__b4ed6ac64f05
-- name    : P2M_GlobalTheory_IwaPlace_DualIso_smul_mul_smul_one__b4ed6ac64f05
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:18:24.577144+00:00
-- url     : https://prove2.me/theorems/70f3a8ed-13f7-5163-88df-880b67e02a78
-- title:
--   P2 M Global Theory Iwa Place Dual Iso smul mul smul one  b4ed6ac64f05: P2 M Global Theory Iwa Place Dual Iso smul mul smul one  b4ed6ac64f05
-- statement:
--   The P2 M Global Theory Iwa Place Dual Iso smul mul smul one  b4ed6ac64f05 construction uses the P2 M Global Theory Iwa Place Dual Iso smul mul smul one  b4ed6ac64f05 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsIsotropicDualColumnsSelfDualLatticeAtPlace.lean#L56-L57

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_71.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsotropicDualColumnsSelfDualLatticeAtPlace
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
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.DualIso
variable {D : D7}

theorem P2M_GlobalTheory_IwaPlace_DualIso_smul_mul_smul_one__b4ed6ac64f05 {ρ : ℕ} (ε w : AE D) (H : Mx D ρ ρ) : (w • H) ⬝ (ε • (1 : Mx D ρ ρ)) = (ε * w) • H := by sorry

alias «GlobalTheory».«IwaPlace».«DualIso».«smul_mul_smul_one'» := P2M_GlobalTheory_IwaPlace_DualIso_smul_mul_smul_one__b4ed6ac64f05
