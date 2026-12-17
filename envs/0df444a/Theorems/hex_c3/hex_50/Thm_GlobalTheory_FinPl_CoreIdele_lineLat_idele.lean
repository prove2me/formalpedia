-- Prove2me | Theorems.hex_c3.hex_50.Thm_GlobalTheory_FinPl_CoreIdele_lineLat_idele
-- name    : GlobalTheory.FinPl.CoreIdele.lineLat_idele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:58:22.705732+00:00
-- url     : https://prove2.me/theorems/c350ca1f-4f23-5b28-a621-f3f349c332af
-- title:
--   Core Idele: line Lat idele
-- statement:
--   The Core Idele construction uses the line Lat idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSumFrame.lean#L81-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSumFrame.lean#L81-L118

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_0b.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValuationXiZeroEqOne
import Definitions.hex_f5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSplitPointFrameCharacterStatement
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineLatticeSelfDual
import Definitions.hex_01.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFractionalIdealOfHermIdeleStatement
import Definitions.hex_ac.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealHermitianSelfDualOfLocalGeneratorStatement
import Definitions.hex_96.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIdeleChangeFinitelyManySplitPlacesStatement
import Definitions.hex_fb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSumFrame
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section

theorem GlobalTheory.FinPl.CoreIdele.lineLat_idele : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : Type) (p : ι → SplitPt D k) (I : List ι) (P : Pl D → Prop), Places p I P → ∀ (L : HSp D) (ζ : Fin L.rank → D.host.E), IsLineVec L ζ → ∀ m : (AE D)ˣ, (∀ x, ¬ P x → ∀ a ∈ idAt D (· = x), a ∈ intAt D (· = x) ↔ (m : AE D) * cA D (m : AE D) * incA D (star ζ ⬝ᵥ L.gram *ᵥ ζ) * a ∈ intAt D (· = x)) → ∃ LL : Lat L, IsSelfDualC L LL ∧ ∀ x, ¬ P x → ∀ a ∈ idAt D (· = x), a • ratV ζ ∈ latV L LL (· = x) ↔ ((m⁻¹ : (AE D)ˣ) : AE D) * a ∈ intAt D (· = x) := by sorry
