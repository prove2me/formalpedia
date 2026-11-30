-- Prove2me | Theorems.hex_85.hex_c2.Thm_PositivityTheory_Xgn_ValuationOrder_stalk_comp
-- name    : PositivityTheory.Xgn.ValuationOrder.stalk_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:34:09.246803+00:00
-- url     : https://prove2.me/theorems/85c26cc6-c117-49d9-b5c1-b69c62ead426
-- title:
--   Valuation Order: stalk comp
-- statement:
--   The Valuation Order construction uses the stalk comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValuationAtCentreOrder.lean#L14-L21

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_46.hex_28.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValuationAtCentreOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.ValuationOrder

theorem PositivityTheory.Xgn.ValuationOrder.stalk_comp {X : Scheme.{0}} {R S : CommRingCat.{0}} [IsLocalRing R] [IsLocalRing S]
    (z : Spec R ⟶ X) (φ : R ⟶ S) :
    X.presheaf.stalkSpecializes (specializes_comp z φ) ≫ Scheme.stalkClosedPointTo (Spec.map φ ≫ z) =
      Scheme.stalkClosedPointTo z ≫ φ := by sorry
