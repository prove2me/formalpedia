-- Prove2me | Theorems.hex_5f.hex_d9.Thm_Formalism_L2_Fam_NPC_locsC_mem
-- name    : Formalism.L2.Fam.NPC.locsC_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:49:13.46662+00:00
-- url     : https://prove2.me/theorems/5fd9d768-c806-5622-9ae6-6c3c58690edf
-- title:
--   NPC: locs C mem
-- statement:
--   The NPC construction uses the locs C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNd.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/NPartCNd.lean#L153-L155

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
variable {H what₂} (B : LocBase0 H what₂)

theorem Formalism.L2.Fam.NPC.locsC_mem (hF : LocsFin B) (j : ℕ) (w : what₂.places.Pl) (i : LocT B) :
    i ∈ locsC B hF j w ↔ jOf B i = j ∧ wOf B i = w := by sorry
