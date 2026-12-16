-- Prove2me | Theorems.hex_4a.hex_f0.Thm_GlobalTheory_GrCl_Normal_exists_perm
-- name    : GlobalTheory.GrCl.Normal.exists_perm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:58:56.010488+00:00
-- url     : https://prove2.me/theorems/4af0f0f9-f0df-5746-a563-6390040d78d4
-- title:
--   Normal: exists perm
-- statement:
--   The Normal construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L18-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GrassmannCellCoordinatesExist.lean#L18-L68

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_5e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CauchyBinetPluckerAndCellCoordinates
import Definitions.hex_93.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GrassmannCellCoordinatesExist
import Theorems.hex_e3.hex_c6.Thm_GlobalTheory_ConjPermutes_exists_perm
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
open GlobalTheory GlobalTheory.GrCl GlobalTheory.GrCl.Normal

theorem GlobalTheory.GrCl.Normal.exists_perm {ι : Type} [Fintype ι] [DecidableEq ι] (n : ℕ) : ∀ A S : Finset ι, (A \ S).card = n →
    A.card = S.card → ∃ w : Equiv.Perm ι, (∀ i, i ∈ A → i ∈ S → w i = i) ∧ (∀ i, i ∉ A → i ∉ S → w i = i) ∧
      ∀ i ∈ A, w i ∈ S := by sorry
