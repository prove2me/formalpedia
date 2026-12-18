-- Prove2me | Theorems.hex_c5.hex_ea.Thm_GlobalTheory_VertTerm_sum_numL_of_prod
-- name    : GlobalTheory.VertTerm.sum_numL_of_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:55:50.487257+00:00
-- url     : https://prove2.me/theorems/c5eafe60-aea8-5cab-b523-1fc2b889265c
-- title:
--   Vert Term: sum num L of prod
-- statement:
--   The Vert Term construction uses the sum num L of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousEvIdxQ.lean#L95-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsHomogeneousEvIdxQ.lean#L95-L128

import Mathlib
import Definitions.hex_02.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymOf
import Definitions.hex_12.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VdivLnIdFalse
import Definitions.hex_4b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousEvIdxQ
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_b2.hex_5e.Thm_GlobalTheory_HTMap_Val_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VertTerm
open GlobalTheory.PairTerm GlobalTheory.TrivFlag

theorem GlobalTheory.VertTerm.sum_numL_of_prod {ι A Comp La : Type} [Fintype Comp] [Fintype La] (w : ι → A) (num : Comp → Multiset A → ℝ)
    (d : ℕ) (a b : ι) (Ch : La → Type) [∀ la, CommRing (Ch la)] [∀ la, Algebra ℚ (Ch la)] (φ : ∀ la, Ch la →ₗ[ℚ] ℚ)
    (cl : ∀ la, ι → Ch la) (t c : La → ℝ) (k : ℝ)
    (h : ∀ ν : Fin d → ι, ∑ x, (num x (w a ::ₘ Finset.univ.val.map fun i => w (ν i)) -
      num x (w b ::ₘ Finset.univ.val.map fun i => w (ν i))) = k * ∑ la, t la * (((φ la (∏ i, cl la (ν i)) : ℚ) : ℝ) / c la))
    {g : MvPolynomial ι ℚ} (hg : g.IsHomogeneous d) :
    ∑ x, numL (num x) (d + 1) (rename w ((X a - X b) * toR g)) =
      k * ∑ la, t la * (((φ la (aeval (cl la) g) : ℚ) : ℝ) / c la) := by sorry
