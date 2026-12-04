-- Prove2me | Theorems.hex_c2.hex_cd.Thm_Formalism_MainNotions_TestSideCounting_map_thAll
-- name    : Formalism.MainNotions.TestSideCounting.map_thAll
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:35:04.667534+00:00
-- url     : https://prove2.me/theorems/c2cd88bd-f355-5aaf-a751-76bbef8262bd
-- title:
--   Test Side Counting: map th All
-- statement:
--   The Test Side Counting construction uses the map th All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestrictedWeightFirstTwoEq.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/RestrictedWeightFirstTwoEq.lean#L11-L32

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_27.hex_f2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideCounting
import Definitions.hex_86.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestrictedWeightFirstTwoEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)

theorem Formalism.MainNotions.TestSideCounting.map_thAll {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (n' m : ℕ) (vec : Fin n' → Bool)
    (P : MvPolynomial (Fin n' × Fin (m + 1)) R) :
    map f (thAll R n' m vec P) = thAll R' n' m vec (map f P) := by sorry
