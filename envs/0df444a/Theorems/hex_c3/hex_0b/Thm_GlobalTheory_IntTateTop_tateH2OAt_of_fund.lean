-- Prove2me | Theorems.hex_c3.hex_0b.Thm_GlobalTheory_IntTateTop_tateH2OAt_of_fund
-- name    : GlobalTheory.IntTateTop.tateH2OAt_of_fund
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:17:01.218564+00:00
-- url     : https://prove2.me/theorems/c30b1566-a5da-49d2-bf8e-c19c695adcae
-- title:
--   Int Tate Top: tate H2 OAt of fund
-- statement:
--   The Int Tate Top construction uses the tate H2 OAt of fund property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralTateH2Top.lean#L145-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralTateH2Top.lean#L145-L284

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_1e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_H2EquivOfTorsionCharacter
import Definitions.hex_26.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntTwoCocycleEqPowSmulOfReductionCoboundary
import Definitions.hex_09.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicCoboundaryOfDivisible
import Definitions.hex_e6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousTwoCocycleMultipleOfFundamental
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalTwoCocycleOfLocalTateDualityStatement
import Definitions.hex_3f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralTateH2Top
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
noncomputable section
open GlobalTheory GlobalTheory.IntTateTop
open GlobalTheory.TateTop Formalism.BasicNotions.Loc GlobalTheory.PadicH2Separated
variable {l : ℕ} [Fact l.Prime]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.IntTateTop.tateH2OAt_of_fund (P : LocPrime l) (K Lf : FinExt l) [CompactSpace ↥(GK K)]
    (χ : ↥(GK K) →* ℤ_[l]ˣ) (c : ↥(GK K) × ↥(GK K) → ℤ_[l])
    (hχc : Continuous (fun g => (χ g : ℤ_[l])))
    (hχ : ∀ g, ((χ g : ℤ_[l]) : ℚ_[l]) = (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l]))
    (hgen : ∀ r, Gen χ r c)
    (hfin : ∀ r : ℕ, 0 < r → Finite (ReciprocityTheory.Gal.H1 (ReciprocityTheory.Gal.charRep
      ((Units.map (PadicInt.toZModPow r : ℤ_[l] →+* ZMod (l ^ r)).toMonoidHom).comp χ)))) :
    Formalism.MainNotions.TruncatedSeriesCountingIdentities.TateDualityH2Integral (P.PD K) ↥Lf.1 ↥(OL Lf) := by sorry
