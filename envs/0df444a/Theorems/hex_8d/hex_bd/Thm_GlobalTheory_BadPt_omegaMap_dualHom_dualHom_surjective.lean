-- Prove2me | Theorems.hex_8d.hex_bd.Thm_GlobalTheory_BadPt_omegaMap_dualHom_dualHom_surjective
-- name    : GlobalTheory.BadPt.omegaMap_dualHom_dualHom_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:33:10.834481+00:00
-- url     : https://prove2.me/theorems/8dbd8443-0977-5d16-9045-06402677ebef
-- title:
--   Bad Pt: omega Map dual Hom dual Hom surjective
-- statement:
--   The Bad Pt construction uses the omega Map dual Hom dual Hom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisiblePolarizationLiftGenericFibre.lean#L28-L34

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_37.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisiblePolarizationLiftGenericFibre
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] {G H L : PDivGroup p O}

theorem GlobalTheory.BadPt.omegaMap_dualHom_dualHom_surjective (f : G ⟶ H) (hf : Function.Surjective (omegaMap _ _ f)) :
    Function.Surjective (omegaMap _ _ (dualHom _ _ (dualHom G H f))) := by sorry
