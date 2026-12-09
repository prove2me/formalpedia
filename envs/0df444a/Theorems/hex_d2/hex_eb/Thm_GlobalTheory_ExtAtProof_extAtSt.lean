-- Prove2me | Theorems.hex_d2.hex_eb.Thm_GlobalTheory_ExtAtProof_extAtSt
-- name    : GlobalTheory.ExtAtProof.extAtSt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:11:14.553261+00:00
-- url     : https://prove2.me/theorems/d2ebb003-1f4b-5c5a-bdf2-8bb37605d2f6
-- title:
--   Ext At Proof: ext At St
-- statement:
--   The Ext At Proof construction uses the ext At St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveOfFlat.lean#L27-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveOfFlat.lean#L27-L121

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_17.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoNearNormalPointOfFiniteBirational
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismExtensionFromGenericPointStatement
import Definitions.hex_12.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMorphismEqOfLocalInjectiveStatement
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantGenericStalkOpenStatement
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.TorRef
open GlobalTheory GlobalTheory.ExtAtProof

theorem GlobalTheory.ExtAtProof.extAtSt : ExtAtSt := by sorry
