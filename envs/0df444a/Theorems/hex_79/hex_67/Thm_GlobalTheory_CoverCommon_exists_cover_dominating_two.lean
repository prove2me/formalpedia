-- Prove2me | Theorems.hex_79.hex_67.Thm_GlobalTheory_CoverCommon_exists_cover_dominating_two
-- name    : GlobalTheory.CoverCommon.exists_cover_dominating_two
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:41:20.386541+00:00
-- url     : https://prove2.me/theorems/79673999-637b-5f44-9be6-8a8661c4e20c
-- title:
--   Cover Common: exists cover dominating two
-- statement:
--   The Cover Common construction uses the exists cover dominating two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommonRefinementCovers.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommonRefinementCovers.lean#L19-L28

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_74.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalFiniteDominantRefinementStatement
import Definitions.hex_7f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverLiftThroughNormalStatement
import Definitions.hex_d3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverDominatingPairStatement
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCovers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverCommon

theorem GlobalTheory.CoverCommon.exists_cover_dominating_two : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V₁ V₂ : Cover Y), ∃ (V : Cover Y) (π₁ : V.X ⟶ V₁.X) (π₂ : V.X ⟶ V₂.X), π₁ ≫ V₁.p = V.p ∧ π₂ ≫ V₂.p = V.p ∧ Lies V V₁ π₁ ∧ Lies V V₂ π₂ := by sorry
