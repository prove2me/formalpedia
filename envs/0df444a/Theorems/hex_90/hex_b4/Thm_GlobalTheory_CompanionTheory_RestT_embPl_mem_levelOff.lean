-- Prove2me | Theorems.hex_90.hex_b4.Thm_GlobalTheory_CompanionTheory_RestT_embPl_mem_levelOff
-- name    : GlobalTheory.CompanionTheory.RestT.embPl_mem_levelOff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:16:41.617314+00:00
-- url     : https://prove2.me/theorems/90b47ceb-d865-5f19-8704-605073a2401a
-- title:
--   Rest T: emb Pl mem level Off
-- statement:
--   The Rest T construction uses the emb Pl mem level Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StTensor.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/StTensor.lean#L132-L141

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_d2.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsFixedOfFinset
import Definitions.hex_77.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrreducibleSmoothAdmissibleStatement
import Definitions.hex_f2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement
import Definitions.hex_2e.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUniqueStatement
import Definitions.hex_27.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitaryClosureLocalComponentsOpen
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_8f.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult CompanionTheory.Rg.Fl
open GlobalTheory.PRep (IsAdmissible fixed)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RestT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.CompanionTheory.RestT.embPl_mem_levelOff {L : Submodule (𝓞 E) (Fin n → E)} {S : Finset (HeightOneSpectrum (𝓞 F))}
    {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) {k : GLoc σ J v} (hk : k ∈ stabLoc σ J L v) :
    emb σ J v k ∈ levelOff σ J L S := by sorry
