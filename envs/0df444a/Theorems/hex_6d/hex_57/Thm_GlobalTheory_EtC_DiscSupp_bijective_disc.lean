-- Prove2me | Theorems.hex_6d.hex_57.Thm_GlobalTheory_EtC_DiscSupp_bijective_disc
-- name    : GlobalTheory.EtC.DiscSupp.bijective_disc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T23:03:27.064481+00:00
-- url     : https://prove2.me/theorems/6d57c38e-64e0-5999-add7-bd73d7ab81ed
-- title:
--   Disc Supp: bijective disc
-- statement:
--   The Disc Supp construction uses the bijective disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveComplexMapQuasiIsoOfUnitSchemes.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveComplexMapQuasiIsoOfUnitSchemes.lean#L32-L50

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ae.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonHypercohomologyOfLocallyExactOnSuppoStatement
import Definitions.hex_dc.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleEqChainMapShiftCompatClassesStatement
import Definitions.hex_c2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBiproductChainMapOfInjectiveFamilyStatement
import Definitions.hex_81.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeIsKInjectiveBijectiveHypercohomologyIStatement
import Definitions.hex_ba.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsComplexExactEtaleLocallyOfNoClassesStatement
import Definitions.hex_75.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveComplexMapQuasiIsoOfUnitSchemes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.DiscSupp

theorem GlobalTheory.EtC.DiscSupp.bijective_disc : ∀ (q : ℕ) [NeZero q] {ι : Type} [Fintype ι] (L : ι → Cx (ZMod q)) (C : Cx (ZMod q)) (d : ι → ℤ) (ψ : ∀ j, Cocycle (L j) C (d j)) (m₀ : ℤ), (∀ j, (L j).IsStrictlyGE m₀) → C.IsStrictlyGE m₀ → (∀ j n, CategoryTheory.Injective ((L j).X n)) → (∀ n, CategoryTheory.Injective (C.X n)) → (∀ U : Scheme.{0}, IsUnit (q : Γ(U, ⊤)) → ∀ n : ℤ, Function.Bijective fun a : ∀ j, CohomologyClass ((chains (ZMod q)).obj (sch.obj U)) (L j) (n - d j) => ∑ j, cpost _ (ψ j) (n - d j) n (by omega) (a j)) → ∀ F : PSh, Inv q (disc.obj F) → ∀ n : ℤ, Function.Bijective fun a : ∀ j, CohomologyClass ((chains (ZMod q)).obj (disc.obj F)) (L j) (n - d j) => ∑ j, cpost _ (ψ j) (n - d j) n (by omega) (a j) := by sorry
