-- Prove2me | Theorems.hex_c4.hex_22.Thm_P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab
-- name    : P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:50:49.48286+00:00
-- url     : https://prove2.me/theorems/c422ca1b-865a-5ec4-9d5a-f611f62ae2f4
-- title:
--   P2 M Global Theory Mean4 O Comb Form met Weight   9a67babae3ab: P2 M Global Theory Mean4 O Comb Form met Weight   9a67babae3ab
-- statement:
--   The P2 M Global Theory Mean4 O Comb Form met Weight   9a67babae3ab construction uses the P2 M Global Theory Mean4 O Comb Form met Weight   9a67babae3ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PnPosOfGeneratesAt.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PnPosOfGeneratesAt.lean#L96-L97

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PnPosOfGeneratesAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CxPts
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.CombForm
variable {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
variable {σ : F →+* ℂ} {Δ : Y.Dv}

theorem P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab (m : C.Met Y σ Δ) (hm : ∀ y, PosAt m y) (c : (toLB Δ).ι) (y : Pts Y σ) :
    (metWeight Δ m hm).φ c y = -Real.log (C.pn Y σ Δ m (C.cx Y σ (c.1.2 : Y.Fn)⁻¹) y) := by sorry

alias «GlobalTheory».«Mean4O».«CombForm».«metWeight_φ» := P2M_GlobalTheory_Mean4O_CombForm_metWeight___9a67babae3ab
