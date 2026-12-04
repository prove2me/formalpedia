-- Prove2me | Theorems.hex_73.hex_64.Thm_CrystallineSemistableComparison_B_cl_mem_of_pow
-- name    : CrystallineSemistableComparison.B.cl_mem_of_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:59:34.578531+00:00
-- url     : https://prove2.me/theorems/73642601-8a37-5bf9-9b43-8bf24429e9c8
-- title:
--   B: cl mem of pow
-- statement:
--   The B construction uses the cl mem of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L36-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/ZariskiEtaleLifting/FCechLoc.lean#L36-L62

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]

theorem CrystallineSemistableComparison.B.cl_mem_of_pow {X : Type w} [AddCommGroup X] [Module R X] (act : A →+* Module.End R X) (V : Submodule R X)
    (hV : ∀ a, ∀ v ∈ V, act a v ∈ V) {m : ℕ} (f : Fin m → A) (hf : Ideal.span (Set.range f) = ⊤) (z : X)
    (h : ∀ k, ∃ n : ℕ, act (f k ^ n) z ∈ V) : z ∈ V := by sorry
