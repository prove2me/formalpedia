-- Prove2me | Theorems.hex_85.hex_8d.Thm_GlobalTheory_St_G_FirstFactorFrame_resChar_residue
-- name    : GlobalTheory.St.G.FirstFactorFrame.resChar_residue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:17:18.083474+00:00
-- url     : https://prove2.me/theorems/858d9088-409f-5412-967d-25df10f1effe
-- title:
--   First Factor Frame: res Char residue
-- statement:
--   The First Factor Frame construction uses the res Char residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceFirstFactorLocalFrame.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SplitPlaceFirstFactorLocalFrame.lean#L38-L41

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_f9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponentsStatement
import Definitions.hex_9e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicPropertiesStatement
import Definitions.hex_9e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FirstComponentsBasisLocalLatticeSplitStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIffStatement
import Definitions.hex_35.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceFirstFactorLocalFrame
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstFactorFrame

theorem GlobalTheory.St.G.FirstFactorFrame.resChar_residue {R : Type} [CommRing R] [IsLocalRing R] (f : R → ℂ) (hadd : ∀ a b, f (a + b) = f a * f b)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal R, f a = 1) (a : R) :
    resChar f hadd hm (IsLocalRing.residue R a) = f a := by sorry
