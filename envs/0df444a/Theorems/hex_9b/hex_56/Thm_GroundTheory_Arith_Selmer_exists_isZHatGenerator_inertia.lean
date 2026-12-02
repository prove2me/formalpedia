-- Prove2me | Theorems.hex_9b.hex_56.Thm_GroundTheory_Arith_Selmer_exists_isZHatGenerator_inertia
-- name    : GroundTheory.Arith.Selmer.exists_isZHatGenerator_inertia
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:59.736916+00:00
-- url     : https://prove2.me/theorems/9b56f09e-0cfa-5466-9a41-3b6fbb03c032
-- title:
--   Selmer: exists is ZHat Generator inertia
-- statement:
--   The Selmer construction uses the exists is ZHat Generator inertia property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SelmerPairing/Unramified.lean#L55-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SelmerPairing/Unramified.lean#L55-L106

import Mathlib
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing
import Definitions.hex_f2.hex_4c.Def_GroundTheory_LocalFields_WildInertia
import Definitions.hex_9b.hex_2d.Def_GroundTheory_ArithmeticGeometry_SelmerPairing_Unramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Selmer
open CategoryTheory CategoryTheory.Limits MonoidalCategory GroundTheory.ProfCoh
universe u
open GroundTheory.LocalField GroundTheory.LocalField.Abstract
variable (K Ω : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.Arith.Selmer.exists_isZHatGenerator_inertia :
    ∃ σ : Gal(Ω/K) ⧸ inertiaGroup K Ω, IsZHatGenerator σ := by sorry
