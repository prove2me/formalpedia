-- Prove2me | Theorems.hex_5d.hex_e1.Thm_GlobalTheory_LeviRelation_relFun_local
-- name    : GlobalTheory.LeviRelation.relFun_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:46:50.668721+00:00
-- url     : https://prove2.me/theorems/5de1ece8-f2c2-5866-a91d-3a8e281e136d
-- title:
--   Levi Relation: rel Fun local
-- statement:
--   The Levi Relation construction uses the rel Fun local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L105-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormPotentialSumSmooth.lean#L105-L157

import Mathlib
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAlgAtlasAtlasOf
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonic
import Definitions.hex_65.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelation
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormPotentialSumSmooth
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.CxPts
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LeviRelation
variable {F : Type} [Field F] [NumberField F] {Y : Var F} {e : ℕ} {M : Man e} (I : ManIs M Y)
  (a : Fin (M.n + 1)) {ι : Type} [Fintype ι] (Δ : ι → Y.Dv) (m : ∀ i, (cxSt F).Met Y (I.ε a) (Δ i))
  (k : ι → ℤ)

theorem GlobalTheory.LeviRelation.relFun_local (Q : ι → LocPot (M.X a)) (hQ : ∀ i, IsPot (I.pt a) (m i) (Q i))
    (hrel : ∑ i, k i • Δ i = 0) (z : M.X a) :
    ∃ u : Y.Fn, ∀ p ∈ ⋂ i, (Q i).U z, UnitAt (under (I.pt a p)) u ∧
      relFun I a Δ m k p = ∑ i, (k i : ℝ) * (Q i).φ z p + Real.log ‖ratVal u (I.pt a p)‖ := by sorry
