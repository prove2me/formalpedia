-- Prove2me | Theorems.hex_ba.hex_9a.Thm_GlobalTheory_Mem_Col2_AdT_LevelElt_mul_comp_eq
-- name    : GlobalTheory.Mem.Col2.AdT.LevelElt.mul_comp_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:07:36.200606+00:00
-- url     : https://prove2.me/theorems/ba9a541d-2646-56a9-b683-85dbe910647d
-- title:
--   Level Elt: mul comp eq
-- statement:
--   The Level Elt construction uses the mul comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelElementSameCharacterNearBad.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelElementSameCharacterNearBad.lean#L29-L31

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_32.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElt
import Definitions.hex_64.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarNe
import Definitions.hex_b6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdAtEntryEqOneOfNotOver
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_89.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelElementSameCharacterNearBad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.LevelElt

theorem GlobalTheory.Mem.Col2.AdT.LevelElt.mul_comp_eq {M N : Type} [Monoid M] [Monoid N] (f : M →* N) (y a b c k : M) (h : f b = f c) :
    f (y * (a * b) * k) = f (y * a * c * k) := by sorry
