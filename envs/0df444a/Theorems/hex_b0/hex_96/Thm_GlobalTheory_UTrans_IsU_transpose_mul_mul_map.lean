-- Prove2me | Theorems.hex_b0.hex_96.Thm_GlobalTheory_UTrans_IsU_transpose_mul_mul_map
-- name    : GlobalTheory.UTrans.IsU.transpose_mul_mul_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T21:21:51.244525+00:00
-- url     : https://prove2.me/theorems/b09626f3-5aac-4095-90ec-996f838c8b48
-- title:
--   Is U: transpose mul mul map
-- statement:
--   The Is U construction uses the transpose mul mul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitaryTransvectionSubmonoidNormalDetOne.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/UnitaryTransvectionSubmonoidNormalDetOne.lean#L10-L20

import Mathlib
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_e9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitaryStatement
import Definitions.hex_36.hex_50.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_UnitaryTransvectionSubmonoidNormalDetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.UTrans GlobalTheory.AdLat
open scoped TensorProduct
open GlobalTheory GlobalTheory.UTrans

theorem GlobalTheory.UTrans.IsU.transpose_mul_mul_map {R : Type} [CommRing R] {n : ℕ} {σ : R →+* R}
    {G γ : Matrix (Fin n) (Fin n) R} (h : IsU σ G γ) : γᵀ * G * γ.map σ = G := by sorry
