-- Prove2me | Theorems.hex_97.hex_a6.Thm_GlobalTheory_HTCount_crysAct_intCast
-- name    : GlobalTheory.HTCount.crysAct_intCast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T00:40:00.474187+00:00
-- url     : https://prove2.me/theorems/97a6805b-2398-552e-9b6e-5acfcc80697b
-- title:
--   HTCount: crys Act int Cast
-- statement:
--   The HTCount construction uses the crys Act int Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceLeHodgeFiltration.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieConditionHodgeSubspaceLeHodgeFiltration.lean#L20-L24

import Mathlib
import Definitions.hex_89.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoords
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Definitions.hex_0f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionModHodgeFiltration
import Definitions.hex_8e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieConditionHodgeSubspaceLeHodgeFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTCount

theorem GlobalTheory.HTCount.crysAct_intCast {p : ℕ} [Fact p.Prime] {D : GlobalTheory.UPel.HT.Datum p} {R : Type} [CommRing R]
    {b : GlobalTheory.UPel.HT.Base D R} {N : ℕ} {k : Type} [Field k] {t : Sp k ⟶ Sp R} (o₀ : GlobalTheory.UPel.HT.Obj b N t)
    (n : ℤ) (h : HdR o₀.A) : crysAct o₀ (algebraMap (𝓞 D.F) D.O (n : 𝓞 D.F)) h = (n : k) • h := by sorry
