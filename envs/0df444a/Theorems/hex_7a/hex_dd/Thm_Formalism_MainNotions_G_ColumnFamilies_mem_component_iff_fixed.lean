-- Prove2me | Theorems.hex_7a.hex_dd.Thm_Formalism_MainNotions_G_ColumnFamilies_mem_component_iff_fixed
-- name    : Formalism.MainNotions.G.ColumnFamilies.mem_component_iff_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:30:02.597386+00:00
-- url     : https://prove2.me/theorems/7addc23d-a765-5cac-95a0-960d78474d6b
-- title:
--   Column Families: mem component iff fixed
-- statement:
--   The Column Families construction uses the mem component iff fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L35-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SubProjectorProductMemStrict.lean#L35-L35

import Definitions.hex_d9.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LowerSetTypesSpan
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G.Joints
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {W : I → Submodule K V} {e : I → Module.End K V}

theorem Formalism.MainNotions.G.ColumnFamilies.mem_component_iff_fixed (h : DecSys W e) (a : I) (x : V) : x ∈ W a ↔ e a x = x := by sorry
