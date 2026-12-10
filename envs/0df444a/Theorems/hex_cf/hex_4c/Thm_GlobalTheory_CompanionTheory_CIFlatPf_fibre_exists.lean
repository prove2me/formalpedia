-- Prove2me | Theorems.hex_cf.hex_4c.Thm_GlobalTheory_CompanionTheory_CIFlatPf_fibre_exists
-- name    : GlobalTheory.CompanionTheory.CIFlatPf.fibre_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:00:47.110884+00:00
-- url     : https://prove2.me/theorems/cf4c8f6b-a83a-5726-9a59-f20cc393e253
-- title:
--   CIFlat Pf: fibre exists
-- statement:
--   The CIFlat Pf construction uses the fibre exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L93-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L93-L109

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.CompanionTheory.CIFlatPf.fibre_exists (R C : Type) [CommRing R] [CommRing C] [Algebra R C] (p : Ideal R) [p.IsPrime]
    (e : p.Fiber C) : ∃ b : R, b ∉ p ∧ ∃ c : C, b • e = (1 : p.ResidueField) ⊗ₜ[R] c := by sorry
