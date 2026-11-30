-- Prove2me | Theorems.hex_56.hex_f5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Inh_isPlaceWeight_const
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.Inh.isPlaceWeight_const
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:43.286568+00:00
-- url     : https://prove2.me/theorems/56f586cb-7e86-4c8c-b93f-8ef2a5b3d5e2
-- title:
--   Inh: is Place Weight const
-- statement:
--   The Inh construction uses the is Place Weight const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L231-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed.lean#L231-L232

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.Ar.Flat.Inh.isPlaceWeight_const (c : ℝ) : IsPlaceWeight (pt F) (RingHom.id F) (fun _ => c) (fun _ => c) := by sorry
