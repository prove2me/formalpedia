-- Prove2me | Theorems.hex_7a.hex_88.Thm_GlobalTheory_UCanon_Principal_isProper_relAmple_kTriv_of_psiUnitOn
-- name    : GlobalTheory.UCanon.Principal.isProper_relAmple_kTriv_of_psiUnitOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:58:10.975999+00:00
-- url     : https://prove2.me/theorems/7a885a65-834c-5420-ba3a-79e1a5a0e2fd
-- title:
--   Principal: is Proper rel Ample k Triv of psi Unit On
-- statement:
--   The Principal construction uses the is Proper rel Ample k Triv of psi Unit On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRelAmpleKTrivOfTrivialisationsGenerate.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsProperRelAmpleKTrivOfTrivialisationsGenerate.lean#L24-L46

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_a1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianProperUniformisedWhereTrivialisationsGene
import Definitions.hex_98.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTripleAbelianLocusProperRelAmple
import Definitions.hex_c1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRelAmpleKTrivOfTrivialisationsGenerate
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UCanon GlobalTheory.UCanon.Principal

theorem GlobalTheory.UCanon.Principal.isProper_relAmple_kTriv_of_psiUnitOn : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (f : R), (∀ y, PsiUnitOn P.D.toPre y (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))) → ∀ tO : SAB H (Sp (Localization.Away f)), SABMap tO t (spMap (algebraMap R (Localization.Away f))) → IsProper tO.G.hom ∧ Out.RelAmple tO.G tO.PP.L ∧ Out.KTriv tO.G tO.PP.L := by sorry
