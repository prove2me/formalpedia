-- Prove2me | Theorems.hex_88.hex_70.Thm_GlobalTheory_AdForm_LevChiTop_exists_rat
-- name    : GlobalTheory.AdForm.LevChiTop.exists_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:31:07.366479+00:00
-- url     : https://prove2.me/theorems/88702ab5-09ab-5be9-a33f-077c6eb67bac
-- title:
--   Lev Chi Top: exists rat
-- statement:
--   The Lev Chi Top construction uses the exists rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChiPowOfLevG.lean#L66-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ChiPowOfLevG.lean#L66-L101

import Mathlib
import Definitions.hex_dd.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PinColL
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_98.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StpTopIdxEq
import Definitions.hex_4b.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtMMulVecFix
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_32.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ChiPowOfLevG
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_NormSum_RepAt_exists_rat
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.LevChiTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
open GlobalTheory.Mem.Col2.TilX
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]

theorem GlobalTheory.AdForm.LevChiTop.exists_rat (hc : CMData F E) {n m : ℕ} (hm : 0 < m) (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ P ∈ Q, conjPrime₂ P ∉ Q)
    (H : Subgroup (GL (Fin n) (AfE F E))) (hH : ∀ P ∈ Q, ∃ N : ℕ, ∀ w ∈ UAd hc n, Deep P N w → w ^ m ∈ H)
    (g : GL (Fin n) (AfE F E)) :
    ∃ z ∈ H, ∀ P ∈ Q, ∃ γ : GL (Fin n) E, ∀ r s, adAt F P ((g * z).1 r s) = algebraMap E (P.adicCompletion E) (γ.1 r s) := by sorry
