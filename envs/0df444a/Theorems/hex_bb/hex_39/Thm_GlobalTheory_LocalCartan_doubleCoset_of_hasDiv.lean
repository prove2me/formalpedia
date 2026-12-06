-- Prove2me | Theorems.hex_bb.hex_39.Thm_GlobalTheory_LocalCartan_doubleCoset_of_hasDiv
-- name    : GlobalTheory.LocalCartan.doubleCoset_of_hasDiv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:46:29.701486+00:00
-- url     : https://prove2.me/theorems/bb390dca-bde9-5dfc-96ae-1411ae4c4d0b
-- title:
--   Local Cartan: double Coset of has Div
-- statement:
--   The Local Cartan construction uses the double Coset of has Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSameDoubleCosetOfHasElementaryDivisorsDefinit.lean#L19-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSameDoubleCosetOfHasElementaryDivisorsDefinit.lean#L19-L46

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_16.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorIndicatorMemHecke
import Definitions.hex_f7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCoset
import Definitions.hex_c8.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FixedPlaceUnitaryLocalPointsEquivLocalUnitaryGro
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_11.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnramifiedNonsplitExistsConjInvolutionUniformise
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSameDoubleCosetOfHasElementaryDivisorsDefinit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR.Mult Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefTransfer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalCartan

theorem GlobalTheory.LocalCartan.doubleCoset_of_hasDiv : ∀ (D : D7) [IsCMField D.host.E] (n : ℕ) (P : HeightOneSpectrum (𝓞 D.host.E)) (d : List ℤ)
    (x y : UA D.host.E n), x ∈ locU n P → y ∈ locU n P →
    HasDiv (Ov D.host.E P) d (cLoc P x) → HasDiv (Ov D.host.E P) d (cLoc P y) →
    ∃ k₁ ∈ KP (D := D) n P, ∃ k₂ ∈ KP (D := D) n P, y = k₁ * x * k₂ := by sorry
