-- Prove2me | Theorems.hex_d0.hex_53.Thm_GlobalTheory_CompanionTheory_CIFlatPf_isRegular_fibre
-- name    : GlobalTheory.CompanionTheory.CIFlatPf.isRegular_fibre
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T10:07:04.862055+00:00
-- url     : https://prove2.me/theorems/d05344da-c2f1-5427-8489-a4d8fa728e75
-- title:
--   CIFlat Pf: is Regular fibre
-- statement:
--   The CIFlat Pf construction uses the is Regular fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L12-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CechFlatComplex.lean#L12-L81

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_04.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FlatQuotientWeaklyRegular
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
import Definitions.hex_eb.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocalizationOfIsStandardSmooth
import Definitions.hex_32.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CechFlatComplex
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.CompanionTheory.CIFlatPf.isRegular_fibre (k E : Type) [Field k] [CommRing E] [Algebra k E] (g : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension g k E] (f : Fin g → E)
    (hA : IsArtinianRing (E ⧸ Ideal.span (Set.range f))) (Q : Ideal E) [Q.IsPrime]
    (hQ : Ideal.span (Set.range f) ≤ Q) :
    IsRegular (Localization.AtPrime Q) (List.ofFn fun i => algebraMap E (Localization.AtPrime Q) (f i)) := by sorry
