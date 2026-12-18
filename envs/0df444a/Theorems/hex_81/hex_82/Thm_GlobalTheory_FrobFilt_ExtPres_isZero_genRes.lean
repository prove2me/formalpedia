-- Prove2me | Theorems.hex_81.hex_82.Thm_GlobalTheory_FrobFilt_ExtPres_isZero_genRes
-- name    : GlobalTheory.FrobFilt.ExtPres.isZero_genRes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:02.035269+00:00
-- url     : https://prove2.me/theorems/8182441d-e00b-5c55-b1ab-9067d95d58a0
-- title:
--   Ext Pres: is Zero gen Res
-- statement:
--   The Ext Pres construction uses the is Zero gen Res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationExtensionClosed.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PresentationExtensionClosed.lean#L116-L119

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_c3.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroPresZeroMod
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_b1.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationExtensionClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.FrobFilt
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrobFilt GlobalTheory.FrobFilt.ExtPres
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}

theorem GlobalTheory.FrobFilt.ExtPres.isZero_genRes (P : Pres B) {M : B.X.Modules} (e : M ≅ P.mod) : IsZero (B.genRes.obj M) := by sorry
