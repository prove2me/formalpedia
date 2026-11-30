-- Prove2me | Theorems.hex_a8.hex_48.Thm_P2M_GlobalTheory_AnPer_perCl_smul__0c5166a78326
-- name    : P2M_GlobalTheory_AnPer_perCl_smul__0c5166a78326
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:00:00.927167+00:00
-- url     : https://prove2.me/theorems/a848a60a-a52c-5e96-9983-3377d6e21a4f
-- title:
--   P2 M Global Theory An Per per Cl smul  0c5166a78326: P2 M Global Theory An Per per Cl smul  0c5166a78326
-- statement:
--   The P2 M Global Theory An Per per Cl smul  0c5166a78326 construction uses the P2 M Global Theory An Per per Cl smul  0c5166a78326 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrationOverCyclesHom.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegrationOverCyclesHom.lean#L29-L35

import Mathlib
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_f9.hex_81.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FamUnif
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsExistAffineZeroSectionStatement
import Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodsOfDeRhamClassesUniqueStatement
import Definitions.hex_5f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegrationOverCyclesHom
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
open TopologicalSpace Filter Topology
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CatCoh GlobalTheory.PeriodFamily
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AnPer

theorem P2M_GlobalTheory_AnPer_perCl_smul__0c5166a78326 {I : Type} [Fintype I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} (K : Charts F)
    (a : Hol F.V) (p r : Λ →+ Hol F.V) (h : ∀ l, r l = a * p l) : K.perCl r = a • K.perCl p := by sorry

alias «GlobalTheory».«AnPer».«perCl_smul'» := P2M_GlobalTheory_AnPer_perCl_smul__0c5166a78326
