-- Prove2me | Theorems.hex_b4.hex_fd.Thm_GlobalTheory_TwHkSS_hkSS_of_sides
-- name    : GlobalTheory.TwHkSS.hkSS_of_sides
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:34:58.339746+00:00
-- url     : https://prove2.me/theorems/b4fda237-ebbd-5f8b-84b2-388a5127e9b9
-- title:
--   Tw Hk SS: hk SS of sides
-- statement:
--   The Tw Hk SS construction uses the hk SS of sides property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HkSSOfSides.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HkSSOfSides.lean#L14-L21

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_71.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfRowsGuarded
import Definitions.hex_2d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HkSSOfSides
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwHkSS

theorem GlobalTheory.TwHkSS.hkSS_of_sides : ∀ (D : D7) (X : RealSide D) (E : IntegralHeckeForms.XD D) (Y : SerSide X E), CommG D → HkComm D → SupFull D → HkSS D := by sorry
