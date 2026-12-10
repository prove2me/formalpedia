-- Prove2me | Theorems.hex_53.hex_28.Thm_Formalism_L2_GlobalTheoryTheory_ColValS_hform_eq
-- name    : Formalism.L2.GlobalTheoryTheory.ColValS.hform_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T01:07:47.329138+00:00
-- url     : https://prove2.me/theorems/53289d57-76a7-52f7-8d65-875490c75bec
-- title:
--   Col Val S: hform eq
-- statement:
--   The Col Val S construction uses the hform eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/ColMemOfIsLocBasis.lean#L15-L17

import Definitions.hex_63.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocInd
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_c4.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_CoefficientMapSurjective
import Definitions.hex_2c.hex_ed.Def_Formalism_LocalToGlobal_GlobalTheory_ColMemOfIsLocBasis
import Theorems.hex_f2.hex_97.Thm_Formalism_L2_Geo_Def_G1_hform_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.ColValS
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.ColValS.hform_eq (σ : K →+* K) (J : Matrix (Fin n) (Fin n) K) (x y : Fin n → K) :
    Formalism.UG.hform σ J x y = (fun i => σ (x i)) ⬝ᵥ (J *ᵥ y) := by sorry
