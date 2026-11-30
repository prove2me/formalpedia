-- Prove2me | Theorems.hex_a3.hex_7b.Thm_GlobalTheory_CompanionTheory_CoefUpTo_coef_upTo
-- name    : GlobalTheory.CompanionTheory.CoefUpTo.coef_upTo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:13:28.037123+00:00
-- url     : https://prove2.me/theorems/a37b5352-8635-546f-98c2-960006ae28ba
-- title:
--   Coef Up To: coef up To
-- statement:
--   The Coef Up To construction uses the coef up To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatTransUpToSqPullback.lean#L9-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NatTransUpToSqPullback.lean#L9-L58

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_af.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatTransUpToSqPullback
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefUpTo

theorem GlobalTheory.CompanionTheory.CoefUpTo.coef_upTo : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
    {F F' : C ⥤ ModuleCat.{w} R} (α : F ⟶ F') (s : R), (∀ T, UpTo s (α.app T).hom) →
    ∀ n, UpTo (s ^ 2) ((Mor.ofNatTrans α).pull n) := by sorry
