-- Prove2me | Theorems.hex_b8.hex_3f.Thm_GlobalTheory_CompanionTheory_KumPowProof_res_smap
-- name    : GlobalTheory.CompanionTheory.KumPowProof.res_smap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:27:18.781911+00:00
-- url     : https://prove2.me/theorems/b83f4d92-a0ca-565f-b02d-a95b192ec115
-- title:
--   Kum Pow Proof: res smap
-- statement:
--   The Kum Pow Proof construction uses the res smap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsKumPow.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsKumPow.lean#L22-L25

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_29.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsKumPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KumPowProof

theorem GlobalTheory.CompanionTheory.KumPowProof.res_smap {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec F U) :
    Sec.res g (Sec.map φ x) = Sec.map φ (Sec.res g x) := by sorry
