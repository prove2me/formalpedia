-- Prove2me | Theorems.hex_cb.hex_60.Thm_GlobalTheory_CompanionTheory_RgSplit_decomp
-- name    : GlobalTheory.CompanionTheory.RgSplit.decomp
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:55:44.434594+00:00
-- url     : https://prove2.me/theorems/cb60ae2e-9b53-480a-b2bc-d28963368dcb
-- title:
--   Rg Split: decomp
-- statement:
--   The Rg Split construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SplittingOfSandwichAndPairing.lean#L129-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SplittingOfSandwichAndPairing.lean#L129-L131

import Mathlib
import Definitions.hex_1f.hex_c1.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StSandwich
import Definitions.hex_16.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SplittingOfSandwichAndPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.FlB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgSplit
variable {L : Type} [NontriviallyNormedField L] {V : Type} [AddCommGroup V] [Module L V]
  {s : L →+* L} {h : V → V → L}

theorem GlobalTheory.CompanionTheory.RgSplit.decomp (hh : IsHerm s h) (δ : L) (e f x : V) :
    x = ca hh δ f x • e + cb hh δ e x • f + pr hh δ e f x := by sorry
