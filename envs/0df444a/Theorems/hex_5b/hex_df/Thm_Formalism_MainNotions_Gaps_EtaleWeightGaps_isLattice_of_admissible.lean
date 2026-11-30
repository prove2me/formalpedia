-- Prove2me | Theorems.hex_5b.hex_df.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isLattice_of_admissible
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.isLattice_of_admissible
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:00:03.321518+00:00
-- url     : https://prove2.me/theorems/5bdff81e-a36e-5da7-8745-20018fddc55e
-- title:
--   Etale Weight Gaps: is Lattice of admissible
-- statement:
--   The Etale Weight Gaps construction uses the is Lattice of admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IsLatticeOfAdmissible.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/IsLatticeOfAdmissible.lean#L54-L55

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.T0
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.isLattice_of_admissible (h : WeightAlgebra.adm1 B) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (ka : WeightFamilies.Wt D j) :
    Submodule.IsLattice B.KO (B.Mlat j ka) := by sorry
