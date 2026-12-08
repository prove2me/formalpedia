-- Prove2me | Theorems.hex_4b.hex_d6.Thm_Formalism_MainNotions_TestSideCounting_map_opWord
-- name    : Formalism.MainNotions.TestSideCounting.map_opWord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T02:10:39.00469+00:00
-- url     : https://prove2.me/theorems/4bd64a4e-fadf-5e9c-bd5c-d272dc9bd964
-- title:
--   Test Side Counting: map op Word
-- statement:
--   The Test Side Counting construction uses the map op Word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/FirstWeightLeConductor.lean#L27-L34

import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Th0 Lin Aa kapR kap thF)
open Formalism.L2.G.Model.TS (fockR)
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det kp_lamAt_antitone)

theorem Formalism.MainNotions.TestSideCounting.map_opWord {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {n' k : ℕ}
    (l : List (Fin n' × (Fin k × Fin k))) (f : MvPolynomial (Fin n' × Fin k) R) :
    map φ (opWord l f) = opWord l (map φ f) := by sorry
