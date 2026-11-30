-- Prove2me | Theorems.hex_98.hex_e3.Thm_Formalism_L2_G_Model_rel_sub
-- name    : Formalism.L2.G.Model.rel_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:26:51.526424+00:00
-- url     : https://prove2.me/theorems/98e388d5-6d19-5c89-94c2-60e2915b0f8e
-- title:
--   Model: rel sub
-- statement:
--   The Model construction uses the rel sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/SpanTopOf.lean#L37-L39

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

theorem Formalism.L2.G.Model.rel_sub {u u' : Module.End K (VK K k ν)} {U U' : Module.End K (PK K k)} (h1 : Rel u U)
    (h2 : Rel u' U') : Rel (u - u') (U - U') := by sorry
