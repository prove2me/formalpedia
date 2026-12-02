-- Prove2me | Theorems.hex_d8.hex_cf.Thm_GlobalTheory_CompanionTheory_CstE_KapRedP_map_nsmul_twGen
-- name    : GlobalTheory.CompanionTheory.CstE.KapRedP.map_nsmul_twGen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:27:19.006406+00:00
-- url     : https://prove2.me/theorems/d8cf24b2-451b-5897-a5c3-2278f3e5262a
-- title:
--   Kap Red P: map nsmul tw Gen
-- statement:
--   The Kap Red P construction uses the map nsmul tw Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapNsmulTwGen.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapNsmulTwGen.lean#L20-L22

import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_c6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapNsmulTwGen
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CstE GlobalTheory.CompanionTheory.CstE.KapRedP

theorem GlobalTheory.CompanionTheory.CstE.KapRedP.map_nsmul_twGen {q : ℕ} (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (c : ℕ) :
    Sec.map (resι _ (tw q i)) (c • twGen i ζ) = c • resGen i ζ := by sorry
