-- Prove2me | Theorems.hex_60.hex_cc.Thm_GlobalTheory_FinPl_placesToAdeles_all
-- name    : GlobalTheory.FinPl.placesToAdeles_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:48:23.587773+00:00
-- url     : https://prove2.me/theorems/60cc26f2-041d-5fe1-b4ff-9bbf1de28a3f
-- title:
--   Fin Pl: places To Adeles all
-- statement:
--   The Fin Pl construction uses the places To Adeles all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacewiseToAdelicDecompositionForall.lean#L195-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlacewiseToAdelicDecompositionForall.lean#L195-L195

import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_e6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacuaStatement
import Definitions.hex_c0.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualImageAdelicPointWittCoreStatement
import Definitions.hex_cb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticesAgreeAlmostEverywhereStatement
import Definitions.hex_21.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl

theorem GlobalTheory.FinPl.placesToAdeles_all : ∀ D : D7, PlacesToAdeles D := by sorry
