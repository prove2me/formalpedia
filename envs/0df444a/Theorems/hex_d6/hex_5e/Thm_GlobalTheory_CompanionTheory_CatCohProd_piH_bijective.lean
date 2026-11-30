-- Prove2me | Theorems.hex_d6.hex_5e.Thm_GlobalTheory_CompanionTheory_CatCohProd_piH_bijective
-- name    : GlobalTheory.CompanionTheory.CatCohProd.piH_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:13:29.799126+00:00
-- url     : https://prove2.me/theorems/d65e45b1-abdb-51d1-9066-6e37a4077a05
-- title:
--   Cat Coh Prod: pi H bijective
-- statement:
--   The Cat Coh Prod construction uses the pi H bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiHBijective.lean#L28-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PiHBijective.lean#L28-L69

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatCohProd
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type w}

theorem GlobalTheory.CompanionTheory.CatCohProd.piH_bijective : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {ι : Type w}
    (F : ι → (C ⥤ ModuleCat.{w} R)) (n : ℕ),
    Function.Bijective fun (x : H (piF F) n) (i : ι) => (piProj F i).pull n x := by sorry
