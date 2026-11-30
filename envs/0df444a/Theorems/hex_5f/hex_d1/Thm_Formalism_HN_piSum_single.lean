-- Prove2me | Theorems.hex_5f.hex_d1.Thm_Formalism_HN_piSum_single
-- name    : Formalism.HN.piSum_single
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:56:28.405796+00:00
-- url     : https://prove2.me/theorems/5fd10910-5f7c-4801-b5ff-e5eff2642ee8
-- title:
--   HN: pi Sum single
-- statement:
--   The HN construction uses the pi Sum single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/PiSumForallInsertOnly.lean#L105-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HarderNarasimhan/HarderNarasimhanProofs/PiSumForallInsertOnly.lean#L105-L126

import Definitions.hex_a7.hex_4b.Def_Formalism_HarderNarasimhan_DegSupermodZ
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_5d.hex_0e.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_DiscreteTopologyOfLe
import Definitions.hex_63.hex_5a.Def_Formalism_LatticeSlopes_LatticeSlopesProofs_ShortVector
import Definitions.hex_ed.hex_86.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PiSumForallInsertOnly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Submodule
noncomputable section
open Formalism Formalism.HN
variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
variable (ρ : ∀ i, V i →+ E i)
variable [∀ i, FiniteDimensional ℝ (E i)]

theorem Formalism.HN.piSum_single (i : ι) (N : Submodule R (V i)) (hN : IsLat (ρ i) N) :
    IsLat (piReal ρ) (N.map (LinearMap.single R V i)) ∧
    rk (piReal ρ) (N.map (LinearMap.single R V i)) = rk (ρ i) N ∧
    deg (piReal ρ) (N.map (LinearMap.single R V i)) = deg (ρ i) N := by sorry
