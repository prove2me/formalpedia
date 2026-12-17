-- Prove2me | Theorems.hex_9e.hex_22.Thm_GlobalTheory_ConstLat_IsoSecond_form_le
-- name    : GlobalTheory.ConstLat.IsoSecond.form_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:58:23.475912+00:00
-- url     : https://prove2.me/theorems/9e228912-805e-5733-95a0-7e5f293f9663
-- title:
--   Iso Second: form le
-- statement:
--   The Iso Second construction uses the form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverChartLatticeTransform.lean#L42-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoverChartLatticeTransform.lean#L42-L78

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_20.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenbasisEquationDataPrimePower
import Definitions.hex_d7.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransform
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.IsoSecond

theorem GlobalTheory.ConstLat.IsoSecond.form_le {K : Type} [Field K] (w : AbsoluteValue K ℝ) (hw : IsNonarchimedean w) {N g : ℕ}
    (P Q J : Matrix (Fin N) (Fin N) K) (H : Matrix (Fin N) (Fin g) K) (B : Matrix (Fin g) (Fin g) K) (n : K) (hn : n ≠ 0)
    (ε : ℝ) (hPQ : P * Q = 1) (hQ : ∀ i j, w (n * Q i j) ≤ 1) (hU : ∀ i j, w ((P * H * B) i j) ≤ 1)
    (hiso : ∀ u u' : Fin g → K, supN w (H.mulVec u) ≤ 1 → supN w (H.mulVec u') ≤ 1 →
      w (dotProduct (H.mulVec u) (J.mulVec (H.mulVec u'))) ≤ ε) (i j : Fin g) :
    w (((P * H * B).transpose * (Q.transpose * J * Q) * (P * H * B)) i j) ≤ ε / w n ^ 2 := by sorry
