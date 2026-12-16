-- Prove2me | Theorems.hex_60.hex_1a.Thm_GlobalTheory_SmallDVR_exists_small_cdvr_of_localHom
-- name    : GlobalTheory.SmallDVR.exists_small_cdvr_of_localHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:54:21.187732+00:00
-- url     : https://prove2.me/theorems/601abac0-352b-5523-8f0f-2e4ed0fdbd58
-- title:
--   Small DVR: exists small cdvr of local Hom
-- statement:
--   The Small DVR construction uses the exists small cdvr of local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L80-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCountableCompleteDvrExtension.lean#L80-L121

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_5b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCountableCompleteDvrExtension
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SmallDVR

theorem GlobalTheory.SmallDVR.exists_small_cdvr_of_localHom :
    ∀ (A V : Type) [CommRing A] [IsLocalRing A] [CommRing V] [IsDomain V]
      [IsDiscreteValuationRing V] [CharZero V] (φ : A →+* V), Countable A → IsLocalHom φ →
      (∃ a ∈ maximalIdeal A, φ a ≠ 0) →
      ∃ (T : Formalism.L2.Pj.CDVR) (ψ : A →+* T.V), IsLocalHom ψ ∧ RingHom.ker ψ = RingHom.ker φ ∧
        Cardinal.mk T.V ≤ Cardinal.continuum := by sorry
