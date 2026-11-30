-- Prove2me | Theorems.hex_b9.hex_b1.Thm_Formalism_MainNotions_G_PolBridge_map_mem_Pol_iff
-- name    : Formalism.MainNotions.G.PolBridge.map_mem_Pol_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:05.780506+00:00
-- url     : https://prove2.me/theorems/b9b11912-fd1c-58fb-bc16-c3ef77ffdf7f
-- title:
--   Pol Bridge: map mem Pol iff
-- statement:
--   The Pol Bridge construction uses the map mem Pol iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolBridge.lean#L188-L191

import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.PolBridge
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.PolBridge.map_mem_Pol_iff {O : Type} [CommRing O] [IsDomain O] (f : O →+* K) (hf : Function.Injective f)
    (d : Fin N → ℕ) (G : MvPolynomial (Fin N × Fin r) O) :
    MvPolynomial.map f G ∈ Pol K r d ↔ G ∈ Pol O r d := by sorry
