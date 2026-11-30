-- Prove2me | Theorems.hex_da.hex_37.Thm_Formalism_L2_G_Model_wt_mem
-- name    : Formalism.L2.G.Model.wt_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:27:00.020072+00:00
-- url     : https://prove2.me/theorems/da3721e9-3204-5b3f-a274-d03cf7633046
-- title:
--   Model: wt mem
-- statement:
--   The Model construction uses the wt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L95-L103

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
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
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}

theorem Formalism.L2.G.Model.wt_mem (x : VK K k ν) (μ : Fin k → ℕ) (hx : IsWeightedHomogeneous (rowW k k) (x : PK K k) μ) :
    x ∈ weightSp (EV K k ν) (fun a => (μ a : ℤ)) := by sorry
