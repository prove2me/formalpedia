-- Prove2me | Theorems.hex_ba.hex_fa.Thm_GlobalTheory_KapLat_ModelOfBasis_herm_sum_right
-- name    : GlobalTheory.KapLat.ModelOfBasis.herm_sum_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:57:49.989484+00:00
-- url     : https://prove2.me/theorems/bafaa901-73f1-50bd-ad17-1d9912f913bf
-- title:
--   Model Of Basis: herm sum right
-- statement:
--   The Model Of Basis construction uses the herm sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianModelOfOrthonormalBasis.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHermitianModelOfOrthonormalBasis.lean#L18-L21

import Mathlib
import Definitions.hex_31.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjRelEquiv
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianModelOfOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT GlobalTheory.KapLat
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.KapLat GlobalTheory.KapLat.ModelOfBasis
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)

theorem GlobalTheory.KapLat.ModelOfBasis.herm_sum_right (x y : B.A) {ι : Type} (s : Finset ι) (f : ι → B.A) :
    B.herm x y (∑ k ∈ s, f k) = ∑ k ∈ s, B.herm x y (f k) := by sorry
