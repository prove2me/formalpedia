-- Prove2me | Theorems.hex_6a.hex_ca.Thm_CrystallineSemistableComparison_P_five
-- name    : CrystallineSemistableComparison.P.five
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:13:11.862377+00:00
-- url     : https://prove2.me/theorems/6acac5ae-777d-5ee2-83fc-133a7e557c22
-- title:
--   P: five
-- statement:
--   The P construction uses the five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L278-L383
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/MemBoundariesZeroIff.lean#L278-L383

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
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
open CrystallineSemistableComparison.CechClassBoundaries

theorem CrystallineSemistableComparison.P.five : ∀ {R : Type} [CommRing R] {K : Cx.{w} R} {L : Cx.{w'} R} {M : Cx.{w''} R} (f : Cx.Hom K L (RingHom.id R)) (g : Cx.Hom L M (RingHom.id R)) (hf : ∀ n, Function.Injective (f.f n)) (hfg : ∀ n, Function.Exact (f.f n) (g.f n)) (hg : ∀ n, Function.Surjective (g.f n)) {K' : Cx.{t} R} {L' : Cx.{t'} R} {M' : Cx.{u} R} (f' : Cx.Hom K' L' (RingHom.id R)) (g' : Cx.Hom L' M' (RingHom.id R)) (hf' : ∀ n, Function.Injective (f'.f n)) (hfg' : ∀ n, Function.Exact (f'.f n) (g'.f n)) (hg' : ∀ n, Function.Surjective (g'.f n)) (a : Cx.Hom K K' (RingHom.id R)) (b : Cx.Hom L L' (RingHom.id R)) (c : Cx.Hom M M' (RingHom.id R)) (hab : ∀ n x, b.f n (f.f n x) = f'.f n (a.f n x)) (hbc : ∀ n x, c.f n (g.f n x) = g'.f n (b.f n x)) (s : R), ((∀ n, UpTo s (a.mapH n)) → (∀ n, UpTo s (c.mapH n)) → ∀ n, UpTo (s ^ 3) (b.mapH n)) ∧ ((∀ n, UpTo s (b.mapH n)) → (∀ n, UpTo s (c.mapH n)) → ∀ n, UpTo (s ^ 3) (a.mapH n)) ∧ ((∀ n, UpTo s (a.mapH n)) → (∀ n, UpTo s (b.mapH n)) → ∀ n, UpTo (s ^ 3) (c.mapH n)) := by sorry
