-- Prove2me | Theorems.hex_96.hex_c8.Thm_GroundTheory_ProfCoh_natCast_mul_bockInt
-- name    : GroundTheory.ProfCoh.natCast_mul_bockInt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:51.770908+00:00
-- url     : https://prove2.me/theorems/96c8e399-9ce7-5ffc-8819-44fb90cb7709
-- title:
--   Prof Coh: nat Cast mul bock Int
-- statement:
--   The Prof Coh construction uses the nat Cast mul bock Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L232-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/Bockstein.lean#L232-L241

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_81.hex_e4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_DeltaPairing
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ)
variable {G n}
omit [TopologicalSpace G] [IsTopologicalGroup G]

theorem GroundTheory.ProfCoh.natCast_mul_bockInt [NeZero n] (χ : G → ZMod n)
    (hχ : ∀ g h : G, χ (g * h) = χ g + χ h) (g h : G) :
    (n : ℤ) * bockInt χ g h = (χ g).val + (χ h).val - (χ (g * h)).val := by sorry
