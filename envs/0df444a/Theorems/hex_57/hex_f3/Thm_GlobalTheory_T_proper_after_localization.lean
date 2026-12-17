-- Prove2me | Theorems.hex_57.hex_f3.Thm_GlobalTheory_T_proper_after_localization
-- name    : GlobalTheory.T.proper_after_localization
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:17.243967+00:00
-- url     : https://prove2.me/theorems/57f3fb68-537d-5b49-bf21-86895c1c0b80
-- title:
--   T: proper after localization
-- statement:
--   The T construction uses the proper after localization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProperAfterLocalizationStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProperAfterLocalizationStatement.lean#L11-L12

import Mathlib
import Definitions.hex_b1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperAfterLocalization
import Mathlib
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpansAt
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperAfterLocalizationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.proper_after_localization : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [CharZero R], IsIntegrallyClosed R → ∀ (t : SAB H (Sp R)), GlobalTheory.LN.PolAt t (jK R) → ∀ (C : Type) [Field C] (g : R →+* C), GlobalTheory.LN.PolAt t (spMap g) → ∃ r : R, g r ≠ 0 ∧ ∃ (t' : SAB H (Sp (Localization.Away r))) (_ : SABMap t' t (spMap (algebraMap R (Localization.Away r)))), IsProper t'.G.hom ∧ RelAmple t'.G t'.PP.L ∧ KTriv t'.G t'.PP.L := by sorry
