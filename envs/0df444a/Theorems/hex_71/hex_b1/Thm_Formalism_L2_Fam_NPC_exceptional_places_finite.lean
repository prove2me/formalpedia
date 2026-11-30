-- Prove2me | Theorems.hex_71.hex_b1.Thm_Formalism_L2_Fam_NPC_exceptional_places_finite
-- name    : Formalism.L2.Fam.NPC.exceptional_places_finite
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:49:59.45237+00:00
-- url     : https://prove2.me/theorems/71b10b31-38a6-5cee-97d9-6381e9fc4f54
-- title:
--   NPC: exceptional places finite
-- statement:
--   The NPC construction uses the exceptional places finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNd.lean#L112-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNd.lean#L112-L118

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
attribute [instance] LocBase0.ringOc LocBase0.domOc LocBase0.dvrOc LocBase0.topOc LocBase0.trOc LocBase0.acgV LocBase0.modV
  LocBase0.modVO LocBase0.towV

theorem Formalism.L2.Fam.NPC.exceptional_places_finite (l : ℕ) : (exceptionalPlaces H l).Finite := by sorry
