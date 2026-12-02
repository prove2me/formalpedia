-- Prove2me | Theorems.hex_b7.hex_86.Thm_GlobalTheory_CompanionTheory_EdgeRes_sec_map_res
-- name    : GlobalTheory.CompanionTheory.EdgeRes.sec_map_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:21.624078+00:00
-- url     : https://prove2.me/theorems/b7861a6e-8484-5075-b316-2a23993a8b39
-- title:
--   Edge Res: sec map res
-- statement:
--   The Edge Res construction uses the sec map res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecMapRes.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecMapRes.lean#L7-L10

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_cd.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecMapRes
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeRes

theorem GlobalTheory.CompanionTheory.EdgeRes.sec_map_res {R : Type} [CommRing R] {F G : Shv R} (φ : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (y : Sec F U) :
    Sec.map φ (Sec.res g y) = Sec.res g (Sec.map φ y) := by sorry
