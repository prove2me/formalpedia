-- Prove2me | Theorems.hex_70.hex_a5.Thm_GroundTheory_ProfCoh_pairingRes_zmodMulPairing
-- name    : GroundTheory.ProfCoh.pairingRes_zmodMulPairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:37:55.917327+00:00
-- url     : https://prove2.me/theorems/70a520d7-485c-5d18-a9e3-87b7412411c6
-- title:
--   Prof Coh: pairing Res zmod Mul Pairing
-- statement:
--   The Prof Coh construction uses the pairing Res zmod Mul Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L207-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseFormal.lean#L207-L210

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G K : Type u} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TotallyDisconnectedSpace K] (ψ : K →* G) {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep (Rep.res ψ D)] [IsDiscreteRep (Rep.res ψ (zmodRep.{u} G n))] (hD : ∀ d : D, n • d = 0)
omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K]
  [IsDiscreteRep (Rep.res ψ D)] [IsDiscreteRep (Rep.res ψ (zmodRep.{u} G n))]

theorem GroundTheory.ProfCoh.pairingRes_zmodMulPairing :
    pairingRes ψ (zmodMulPairing n D hD) =
      (β_ (Rep.res ψ (zmodRep.{u} G n)) (Rep.res ψ D)).hom ≫ pairingRes ψ (zmodMulPairingRight n D hD) := by sorry
