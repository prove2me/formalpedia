-- Prove2me | Theorems.hex_bb.hex_55.Thm_GlobalTheory_AdaptCongr_not_mem_of_coprime
-- name    : GlobalTheory.AdaptCongr.not_mem_of_coprime
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:48:10.286484+00:00
-- url     : https://prove2.me/theorems/bb5555e4-a8d9-5389-af83-6d5ee9eef247
-- title:
--   Adapt Congr: not mem of coprime
-- statement:
--   The Adapt Congr construction uses the not mem of coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsAdaptedCongr.lean#L99-L102

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdaptCongr
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.Move

theorem GlobalTheory.AdaptCongr.not_mem_of_coprime {R : Type} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) {a b : ℕ} (h : a.Coprime b)
    (hb : (b : R) ∈ I) : (a : R) ∉ I := by sorry
