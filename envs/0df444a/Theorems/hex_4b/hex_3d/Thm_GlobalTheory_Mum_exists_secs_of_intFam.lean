-- Prove2me | Theorems.hex_4b.hex_3d.Thm_GlobalTheory_Mum_exists_secs_of_intFam
-- name    : GlobalTheory.Mum.exists_secs_of_intFam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T03:00:06.826408+00:00
-- url     : https://prove2.me/theorems/4b3d7364-d189-5b23-bb2a-fde98dd53168
-- title:
--   Mum: exists secs of int Fam
-- statement:
--   The Mum construction uses the exists secs of int Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecsOfIntFam.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSecsOfIntFam.lean#L14-L15

import Definitions.hex_31.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLeadOfUnif
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_61.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailRest
import Definitions.hex_e3.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMapThetaExpansionAllTraitsStatement
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOriginNormalisationUnitAtTraitsStatement
import Definitions.hex_36.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSectionNormalisedUnitAtTraitsStatement
import Definitions.hex_d0.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSecsOfIntFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_secs_of_intFam : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (D : DegData R (maximalIdeal R)) (C : LabCover D), (∃ j₀ : ℕ, ∀ j ≥ j₀, ∃ Φ : IntFam (maximalIdeal R) D.toPre (C.n ^ j) → SecK C.P.L.L C.α (C.n ^ j), ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ u : Wˣ, ∀ F, T.Exp 1 u (Φ F) F) ∧ ∀ F₁ : IntFam (maximalIdeal R) D.toPre 1, ∃ θ : SecK C.P.L.L C.α 1, ∀ (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (T : Trait C W), ∃ u : Wˣ, T.Exp 1 u θ F₁ := by sorry
