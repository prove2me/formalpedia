-- Prove2me | Theorems.hex_85.hex_65.Thm_Formalism_L2_SG_PoincareInHH_Cut_mulVec_mem_span_of_fix
-- name    : Formalism.L2.SG.PoincareInHH.Cut.mulVec_mem_span_of_fix
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:43:37.915654+00:00
-- url     : https://prove2.me/theorems/85659b77-823b-5551-8942-fb3eed4b3a9d
-- title:
--   Cut: mul Vec mem span of fix
-- statement:
--   The Cut construction uses the mul Vec mem span of fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/InHHAlg.lean#L58-L65

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)

theorem Formalism.L2.SG.PoincareInHH.Cut.mulVec_mem_span_of_fix {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n A) (s : Set (n → A)) (hs : ∀ v ∈ s, M *ᵥ v = v) (y : n → A)
    (hy : y ∈ Submodule.span A s) : M *ᵥ y ∈ Submodule.span A s := by sorry
