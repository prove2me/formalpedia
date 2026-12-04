-- Prove2me | Theorems.hex_5e.hex_65.Thm_GroundTheory_ProfCoh_unitsInvariantOpen_pow
-- name    : GroundTheory.ProfCoh.unitsInvariantOpen_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:02:33.27553+00:00
-- url     : https://prove2.me/theorems/5e65dc48-1211-539e-994c-46dd5c56cdf7
-- title:
--   Prof Coh: units Invariant Open pow
-- statement:
--   The Prof Coh construction uses the units Invariant Open pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalTateDuality/KummerCup.lean#L136-L141

import Mathlib
import Definitions.hex_32.hex_4e.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_Bockstein
import Definitions.hex_53.hex_e7.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_KummerCup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.KummerCupSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory IntermediateField
attribute [local instance 2000] Rep.hV2
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
omit [IsSepClosure K Ksep]

theorem GroundTheory.ProfCoh.unitsInvariantOpen_pow (W : Subgroup Gal(Ksep/K)) (a : (fixedField W)ˣ) (m : ℕ) :
    unitsInvariantOpen W (a ^ m) = m • unitsInvariantOpen W a := by sorry
