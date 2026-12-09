-- Prove2me | Theorems.hex_79.hex_01.Thm_GlobalTheory_ExtAtProof_injective_of_flat
-- name    : GlobalTheory.ExtAtProof.injective_of_flat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:36:16.62699+00:00
-- url     : https://prove2.me/theorems/79010e80-b157-5f57-a293-c787a61780fb
-- title:
--   Ext At Proof: injective of flat
-- statement:
--   The Ext At Proof construction uses the injective of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveOfFlat.lean#L13-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InjectiveOfFlat.lean#L13-L25

import Mathlib
import Definitions.hex_43.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HomExtNormalSt
import Definitions.hex_17.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoNearNormalPointOfFiniteBirational
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MorphismExtensionFromGenericPointStatement
import Definitions.hex_12.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecMorphismEqOfLocalInjectiveStatement
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDominantGenericStalkOpenStatement
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InjectiveOfFlat
import Theorems.hex_58.hex_56.Thm_GlobalTheory_FamilyModel_injective_of_flat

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

theorem GlobalTheory.ExtAtProof.injective_of_flat {A R : Type} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
    (φ : A →+* R) (hφ : φ.Flat) [IsLocalHom φ] : Function.Injective φ := by sorry
