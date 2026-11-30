-- Prove2me | Theorems.hex_7e.hex_39.Thm_GlobalTheory_LatHecke_glMap_std_eq
-- name    : GlobalTheory.LatHecke.glMap_std_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:08.70679+00:00
-- url     : https://prove2.me/theorems/7e398ac6-f799-5b27-a50b-41176ebec212
-- title:
--   Lat Hecke: gl Map std eq
-- statement:
--   The Lat Hecke construction uses the gl Map std eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RelIndexGlMapStandardLatticeOfIntegral.lean#L31-L43

import Mathlib
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
import Definitions.hex_8a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RelIndexGlMapStandardLatticeOfIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatHecke GlobalTheory.SatakeInv
noncomputable section
open GlobalTheory GlobalTheory.LatHecke

theorem GlobalTheory.LatHecke.glMap_std_eq {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
    [Algebra O K] [IsFractionRing O K] {r : ℕ} (A : Matrix (Fin r) (Fin r) O) (g : GL (Fin r) K)
    (hg : (g : Matrix (Fin r) (Fin r) K) = A.map (algebraMap O K)) :
    glMap g (std O K r).1 = (LinearMap.range A.mulVecLin).map (coordIncl O K r) := by sorry
