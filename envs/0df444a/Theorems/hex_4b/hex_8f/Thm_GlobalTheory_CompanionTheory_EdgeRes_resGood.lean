-- Prove2me | Theorems.hex_4b.hex_8f.Thm_GlobalTheory_CompanionTheory_EdgeRes_resGood
-- name    : GlobalTheory.CompanionTheory.EdgeRes.resGood
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:27:20.917988+00:00
-- url     : https://prove2.me/theorems/4b8fad74-d691-549a-8c1e-23c78d6dcfdc
-- title:
--   Edge Res: res Good
-- statement:
--   The Edge Res construction uses the res Good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecMapRes.lean#L12-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecMapRes.lean#L12-L35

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

theorem GlobalTheory.CompanionTheory.EdgeRes.resGood : CrystallineSemistableComparison.E.KapSpec → CrystallineSemistableComparison.E.KapBij → CrystallineSemistableComparison.E.ResZero → CrystallineSemistableComparison.E.ResSplit → CrystallineSemistableComparison.E.ResGood := by sorry
