-- Prove2me | Theorems.hex_9d.hex_b0.Thm_P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:24:56.190202+00:00
-- url     : https://prove2.me/theorems/9db0391c-776e-5133-97b0-aeecb79f73e0
-- title:
--   P2 M Global Theory Companion Theory Ar Cl Sch spec Map chart Val away  cb71b8d1b955: P2 M Global Theory Companion Theory Ar Cl Sch spec Map chart Val away  cb71b8d1b955
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cl Sch spec Map chart Val away  cb71b8d1b955 construction uses the P2 M Global Theory Companion Theory Ar Cl Sch spec Map chart Val away  cb71b8d1b955 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L649-L658
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L649-L658

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open AlgebraicGeometry CategoryTheory HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955 {f g y : rees o x} {d e : ℕ} (hf : f ∈ grading o x d) (hd : 0 < d)
    (hg : g ∈ grading o x e) (hy : y = f * g) (hu : IsUnit (ev f)) (hv : IsUnit (ev y)) :
    Spec.map (CommRingCat.ofHom (chartVal f hu)) ≫ Proj.awayι (grading o x) f hf hd =
      Spec.map (CommRingCat.ofHom (chartVal y hv)) ≫ Proj.awayι (grading o x) y
        (hy ▸ SetLike.mul_mem_graded hf hg) (hd.trans_le (d.le_add_right e)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«ClSch».«specMap_chartVal_awayι» := P2M_GlobalTheory_CompanionTheory_Ar_ClSch_specMap_chartVal_away__cb71b8d1b955
