-- Prove2me | Theorems.hex_d7.hex_62.Thm_GlobalTheory_CompanionTheory_LsRho_mapH_of_comp
-- name    : GlobalTheory.CompanionTheory.LsRho.mapH_of_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:31:22.358762+00:00
-- url     : https://prove2.me/theorems/d762df4a-fa68-5e01-962f-d3d9f7d89e33
-- title:
--   Ls Rho: map H of comp
-- statement:
--   The Ls Rho construction uses the map H of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHCompEqSmul.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapHCompEqSmul.lean#L20-L24

import Mathlib
import Definitions.hex_58.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LsRho
variable {W : Type} [CommRing W]

theorem GlobalTheory.CompanionTheory.LsRho.mapH_of_comp {K L P : Cx.{1} W} (φ : Cx.Hom K L (RingHom.id W)) (ψ : Cx.Hom L P (RingHom.id W))
    (χ : Cx.Hom K P (RingHom.id W)) (n : ℕ) (h : ∀ x, χ.f n x = ψ.f n (φ.f n x)) (u : K.H n) :
    χ.mapH n u = ψ.mapH n (φ.mapH n u) := by sorry
