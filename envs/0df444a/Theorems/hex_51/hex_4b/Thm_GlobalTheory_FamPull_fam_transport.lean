-- Prove2me | Theorems.hex_51.hex_4b.Thm_GlobalTheory_FamPull_fam_transport
-- name    : GlobalTheory.FamPull.fam_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:25:10.307119+00:00
-- url     : https://prove2.me/theorems/514bd62b-cf43-5b90-b105-a12c7cdbe521
-- title:
--   Fam Pull: fam transport
-- statement:
--   The Fam Pull construction uses the fam transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L486-L506
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecScalOneVal.lean#L486-L506

import Mathlib
import Definitions.hex_8f.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabExt
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_36.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnivIdentity
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.FamPull
open GlobalTheory.ArcPull ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.FamPull.fam_transport : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] (D : DegData R (maximalIdeal R)) (W : Type) [CommRing W] [IsDomain W] [IsLocalRing W] (φ : R →+* W) (D' : DegData W (maximalIdeal W)) (hD : IsPullDeg φ D.toPre D'.toPre) (F : Type) [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing W) F], (∀ r, algebraMap (FractionRing R) F (algebraMap R _ r) = algebraMap (FractionRing W) F (algebraMap W _ (φ r))) → ∀ k : ℕ, ∃ Φ : Fam D.toPre F k → Fam D'.toPre F k, Function.Bijective Φ ∧ (∀ s s' s'' : Fam D.toPre F k, (∀ α i, (s''.s α).f i = (s.s α).f i + (s'.s α).f i) → ∀ α i, ((Φ s'').s α).f i = ((Φ s).s α).f i + ((Φ s').s α).f i) ∧ (∀ (c : F) (s s' : Fam D.toPre F k), Fam.IsSmul D.toPre F c s s' → Fam.IsSmul D'.toPre F c (Φ s) (Φ s')) ∧ (∀ (s : Fam D.toPre F k) (F₀ : IntFam (maximalIdeal R) D.toPre k), F₀.Over s → ∀ f' : ∀ x, D'.toPre.SecB k x, (∀ x, PullB hD x (F₀.f (hD.xe x)) (f' x)) → ∀ x, GeneratorPullback.SecScal D'.toPre.P.L (DegPre.famφ D'.toPre F x) (DegPre.famε k) ((Φ s).s x) (D'.toPre.famφB x) (DegPre.famε k) (f' x) (DegPre.prB D'.toPre F).left 1) ∧ (∀ p : QkPt D.toPre F k, ∃ p' : QkPt D'.toPre F k, p'.y = hD.xe.symm p.y ∧ IsPullGtF φ hD F p.g p'.g) ∧ ∀ (p : QkPt D.toPre F k) (p' : QkPt D'.toPre F k), p'.y = hD.xe.symm p.y → IsPullGtF φ hD F p.g p'.g → ((∃ w', GlobalTheory.UT.TXFrame k p' w') → ∃ w, GlobalTheory.UT.TXFrame k p w) ∧ ∀ w, GlobalTheory.UT.TXFrame k p w → ∃ w', GlobalTheory.UT.TXFrame k p' w' ∧ ∀ s s' : Fam D.toPre F k, PhiRel D.toPre F k p w s s' → PhiRel D'.toPre F k p' w' (Φ s) (Φ s') := by sorry
