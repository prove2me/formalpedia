-- Prove2me | Theorems.hex_55.hex_a3.Thm_GlobalTheory_LevelUnique_torsion_eq_of_same_ratios
-- name    : GlobalTheory.LevelUnique.torsion_eq_of_same_ratios
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:50:56.476477+00:00
-- url     : https://prove2.me/theorems/55a3663f-fc13-5389-aa54-a7f9b4103feb
-- title:
--   Level Unique: torsion eq of same ratios
-- statement:
--   The Level Unique construction uses the torsion eq of same ratios property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L245-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L245-L247

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries

theorem GlobalTheory.LevelUnique.torsion_eq_of_same_ratios : Out.Laws → Out.Laws2 → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)] (D : Datum H) (l : Level H) (B : Type) [CommRing B] (bb : Base l B) (S : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l bb s) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (y : Sp F ⟶ S) (V : Type) (x : V → (Over.mk y ⟶ o.t.G)) (k : ℕ) (p p' : Over.mk y ⟶ o.t.G) (good : V → Prop) (s₀ : SecP o.t.PP.L (pullback.fst o.t.G.hom y) k), 1 ≤ k → p ^ k = 1 → p' ^ k = 1 → (∀ m, 1 ≤ m → ∀ u : SecP o.t.PP.L (pullback.fst o.t.G.hom y) m, (∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ o.t.PP.L.U j → sval u (fib (x v)) j = 0) → ∀ i, u.f i = 0) → (∃ i, s₀.f i ≠ 0) → (∀ v j, ⊤ ≤ (x v).left ⁻¹ᵁ o.t.PP.L.U j → sval s₀ (fib (x v)) j ≠ 0 → good v) → (∀ v, good v → ∀ (t₁ t₂ : SecP o.t.PP.L (pullback.fst o.t.G.hom y) k) j j', ⊤ ≤ (x v * p).left ⁻¹ᵁ o.t.PP.L.U j → ⊤ ≤ (x v * p').left ⁻¹ᵁ o.t.PP.L.U j' → sval t₁ (fib (x v * p)) j * sval t₂ (fib (x v * p')) j' = sval t₂ (fib (x v * p)) j * sval t₁ (fib (x v * p')) j') → p = p' := by sorry
