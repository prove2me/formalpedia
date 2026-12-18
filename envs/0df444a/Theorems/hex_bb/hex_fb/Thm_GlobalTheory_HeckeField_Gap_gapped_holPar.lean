-- Prove2me | Theorems.hex_bb.hex_fb.Thm_GlobalTheory_HeckeField_Gap_gapped_holPar
-- name    : GlobalTheory.HeckeField.Gap.gapped_holPar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T09:47:31.927904+00:00
-- url     : https://prove2.me/theorems/bbfb8ad1-ade3-5e5b-abdd-1a4fd0468c6b
-- title:
--   Gap: gapped hol Par
-- statement:
--   The Gap construction uses the gapped hol Par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowEigMemFixedField.lean#L89-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RowEigMemFixedField.lean#L89-L126

import Mathlib
import Definitions.hex_4d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicAtStandardWeylElement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes
import Definitions.hex_a4.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DiscreteSeriesUniqueLargeGap
import Definitions.hex_58.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowEigMemFixedField
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeField GlobalTheory.HeckeField.Gap
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.HeightCounting GlobalTheory.HeightCounting.RatSide
  GlobalTheory.HeckeField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.HeckeField.Gap.gapped_holPar {R : Ranks} (hc : HCParam R) (i : Fin R.m) {p q : ℕ} (hp : p = R.k + i) (hq : q = R.m - (i + 1)) {h : ℚ}
    (hg : ∀ hj : i.1 + 1 < R.m, h ≤ hc.b ⟨i.1 + 1, hj⟩ - hc.b i) :
    Gapped (Formalism.L2.NTheta.holPar p q (Formalism.L2.NTheta.kapW hc p q)) h := by sorry
