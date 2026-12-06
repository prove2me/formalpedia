-- Prove2me | Theorems.hex_b4.hex_82.Thm_GlobalTheory_BigTop_Fun_natCast_mem_under
-- name    : GlobalTheory.BigTop.Fun.natCast_mem_under
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T23:03:54.392418+00:00
-- url     : https://prove2.me/theorems/b4822212-cb0f-511c-9a78-de169c386ca3
-- title:
--   Fun: nat Cast mem under
-- statement:
--   The Fun construction uses the nat Cast mem under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NFunAddOneLtEExpAddCen.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NFunAddOneLtEExpAddCen.lean#L25-L28

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightExceedsCenterBound
import Definitions.hex_e6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAuxiliaryOfIsAuxiliaryCharacter
import Definitions.hex_91.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlacesOkOfModEqOne
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NFunAddOneLtEExpAddCen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_GridChars_natCast_mem_under
import Theorems.hex_4c.hex_a9.Thm_GlobalTheory_GridPlaces_natCast_mem_under

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.ChiGrid Formalism.L2.Host
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts}

theorem GlobalTheory.BigTop.Fun.natCast_mem_under {w : HeightOneSpectrum (𝓞 D.host.E)} {p : ℕ}
    (h : ((p : ℕ) : 𝓞 D.host.E) ∈ w.asIdeal) : ((p : ℕ) : 𝓞 D.host.F) ∈ (w.under (𝓞 D.host.F)).asIdeal := by sorry
