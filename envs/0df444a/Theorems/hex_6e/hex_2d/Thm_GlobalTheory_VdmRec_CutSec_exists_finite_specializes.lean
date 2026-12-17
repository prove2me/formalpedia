-- Prove2me | Theorems.hex_6e.hex_2d.Thm_GlobalTheory_VdmRec_CutSec_exists_finite_specializes
-- name    : GlobalTheory.VdmRec.CutSec.exists_finite_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:14:24.586592+00:00
-- url     : https://prove2.me/theorems/6e2db4e7-f44d-53be-9c8f-146d59ba80ce
-- title:
--   Cut Sec: exists finite specializes
-- statement:
--   The Cut Sec construction uses the exists finite specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosureOfCoheightField.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DimClosureOfCoheightField.lean#L24-L33

import Mathlib
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CodimOneIntegralSubschemeDim
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntersectionNumberZeroSmallImage
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
import Definitions.hex_24.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MemSubringOfLocalInverse
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_d2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosureOfCoheightField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VdmRec GlobalTheory.VdmRec.CutSec
open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ArInt GlobalTheory.Cartier

theorem GlobalTheory.VdmRec.CutSec.exists_finite_specializes {T : Type*} [TopologicalSpace T] [NoetherianSpace T] [QuasiSober T] {C : Set T}
    (hC : IsClosed C) : ∃ G : Set T, G.Finite ∧ G ⊆ C ∧ ∀ x ∈ C, ∃ g ∈ G, g ⤳ x := by sorry
