-- Prove2me | Theorems.hex_a6.hex_d4.Thm_GlobalTheory_Cris_ChernExists_coarsen_pull2
-- name    : GlobalTheory.Cris.ChernExists.coarsen_pull2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:35:58.72956+00:00
-- url     : https://prove2.me/theorems/a6d48e54-b3d4-5f84-9678-28afab3d8b5d
-- title:
--   Chern Exists: coarsen pull2
-- statement:
--   The Chern Exists construction uses the coarsen pull2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L207-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsChernExistsUniqueAndIso.lean#L207-L212

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_36.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineH2SmallCoverBijectiveStatement
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_22.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsChernExistsUniqueAndIso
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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ChernExists
variable {R : Type} [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}} {s : X ⟶ Sp R}
universe v u
variable {C : Type u} [Category.{v} C] (G : C ⥤ Thick γ s)

theorem GlobalTheory.Cris.ChernExists.coarsen_pull2 {ι ι' : Type} (U : ι → X.Opens) (U' : ι' → X.Opens) (h : ∀ j, ∃ i, U' j ≤ U i)
    (z : Cris.H2 γ s) :
    (coarsen U U' h).pull2 ((CoefMap.restrict (O γ s) (IsSmall γ s U).ι).pull2 z) =
      (CoefMap.restrict (O γ s) (IsSmall γ s U').ι).pull2 z := by sorry
