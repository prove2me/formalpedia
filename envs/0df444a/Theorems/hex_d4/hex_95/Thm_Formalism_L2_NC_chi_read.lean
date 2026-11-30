-- Prove2me | Theorems.hex_d4.hex_95.Thm_Formalism_L2_NC_chi_read
-- name    : Formalism.L2.NC.chi_read
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:34:29.957295+00:00
-- url     : https://prove2.me/theorems/d495cf67-8e11-511c-a38e-7b5ad30a2e84
-- title:
--   NC: chi read
-- statement:
--   The NC construction uses the chi read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L60-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L60-L85

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC

theorem Formalism.L2.NC.chi_read {D : D7} {K : NChiData D} (T : NormalizedCharacterCompatibility D K) (a : D.nd.Loc) :
    ReadC D.nd.plOm.1 (D.nd.chi a 1) (iotaC D a) (K.chiH a) (-(D.R.r : ℤ)) := by sorry
