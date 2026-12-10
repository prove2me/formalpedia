-- Prove2me | Theorems.hex_7a.hex_bd.Thm_GlobalTheory_CompanionTheory_CIFlatPf_exists_localization_fibre
-- name    : GlobalTheory.CompanionTheory.CIFlatPf.exists_localization_fibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:04:16.27621+00:00
-- url     : https://prove2.me/theorems/7abde8a1-ba25-5de3-809d-23c0b3c78229
-- title:
--   CIFlat Pf: exists localization fibre
-- statement:
--   The CIFlat Pf construction uses the exists localization fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L111-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L111-L208

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct RingTheory.Sequence
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CIFlatPf

theorem GlobalTheory.CompanionTheory.CIFlatPf.exists_localization_fibre (R C : Type) [CommRing R] [CommRing C] [Algebra R C] (q : Ideal C) [q.IsPrime] :
    ∃ (Q : Ideal ((q.under R).Fiber C)) (_ : Q.IsPrime)
      (e : Localization.AtPrime Q ≃+* (Localization.AtPrime q ⧸
        (q.under R).map (algebraMap R (Localization.AtPrime q)))),
      (∀ c ∈ q, (1 : (q.under R).ResidueField) ⊗ₜ[R] c ∈ Q) ∧
      ∀ c : C, e (algebraMap _ _ ((1 : (q.under R).ResidueField) ⊗ₜ[R] c)) =
        Ideal.Quotient.mk _ (algebraMap C (Localization.AtPrime q) c) := by sorry
