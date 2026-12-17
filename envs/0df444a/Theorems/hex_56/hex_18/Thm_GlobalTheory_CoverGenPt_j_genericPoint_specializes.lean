-- Prove2me | Theorems.hex_56.hex_18.Thm_GlobalTheory_CoverGenPt_j_genericPoint_specializes
-- name    : GlobalTheory.CoverGenPt.j_genericPoint_specializes
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:08:12.707686+00:00
-- url     : https://prove2.me/theorems/5618e3cd-83e8-5dd0-b2ad-1f651c4195af
-- title:
--   Cover Gen Pt: j generic Point specializes
-- statement:
--   The Cover Gen Pt construction uses the j generic Point specializes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverMapGenericPointSpecializes.lean#L36-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverMapGenericPointSpecializes.lean#L36-L44

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_37.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowOfFramesTriv
import Definitions.hex_52.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverMapGenericPointSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.TrivFlag GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.TrueCx
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverGenPt
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CoverGenPt.j_genericPoint_specializes : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y),
    V.j (genericPoint V.G) ⤳ genericPoint V.X := by sorry
