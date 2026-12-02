-- Prove2me | Theorems.hex_97.hex_3d.Thm_GlobalTheory_CompanionTheory_EdgeProduct_res_res
-- name    : GlobalTheory.CompanionTheory.EdgeProduct.res_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:27:22.902097+00:00
-- url     : https://prove2.me/theorems/973d63a6-b757-5cf6-9571-96f127097519
-- title:
--   Edge Product: res res
-- statement:
--   The Edge Product construction uses the res res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecPairApply.lean#L37-L39

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_7b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecPairApply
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EdgeProduct
variable {q : ℕ} {C : Type 1} [Category.{0} C]

theorem GlobalTheory.CompanionTheory.EdgeProduct.res_res {R : Type} [CommRing R] {G : Shv R} {W V U : Scheme.{0}} (g : W ⟶ V) (f : V ⟶ U) (a : Sec G U) :
    Sec.res g (Sec.res f a) = Sec.res (g ≫ f) a := by sorry
