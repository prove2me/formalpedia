-- Prove2me | Theorems.hex_c9.hex_fb.Thm_Formalism_L2_NC_chi_c_read
-- name    : Formalism.L2.NC.chi_c_read
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:00:25.346171+00:00
-- url     : https://prove2.me/theorems/c9fbc3c0-b09b-5e4d-ad46-5e8e308f2f08
-- title:
--   NC: chi c read
-- statement:
--   The NC construction uses the chi c read property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L217-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/RingSpecSidedEmbeddingFixedField.lean#L217-L246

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

theorem Formalism.L2.NC.chi_c_read {D : D7} {K : NChiData D} (T : NormalizedCharacterCompatibility D K) (a : D.nd.Loc) (c : ℕ) (h1 : 1 ≤ c) (h2 : c ≤ D.R.t) :
    ReadC D.nd.plOm.1 (D.nd.chi a c) (iotaC D a) (K.chiH a) (-(D.R.r : ℤ) - 2 * ((c : ℤ) - 1)) := by sorry
