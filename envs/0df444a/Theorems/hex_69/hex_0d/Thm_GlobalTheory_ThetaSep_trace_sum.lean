-- Prove2me | Theorems.hex_69.hex_0d.Thm_GlobalTheory_ThetaSep_trace_sum
-- name    : GlobalTheory.ThetaSep.trace_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:15:51.066774+00:00
-- url     : https://prove2.me/theorems/690d60bd-ef40-5cc1-a81a-a4dbf9fb3630
-- title:
--   Theta Sep: trace sum
-- statement:
--   The Theta Sep construction uses the trace sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaSumsTranslatesVanish.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfThetaSumsTranslatesVanish.lean#L71-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Definitions.hex_17.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaSumsTranslatesVanish
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_56.hex_e5.Thm_GlobalTheory_OpTrace_trace_sum
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThetaSep
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.ThetaSep.trace_sum {κ ι : Type} [Fintype κ] [Fintype ι] {N : ℕ} (e : κ × ι ≃ Fin N) (b : ι → F) (ξ : κ → F)
    (t : Fin N → ℝ) :
    Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (∑ i, mixedEmbedding F (ξ i) * ∑ k, t (e (i, k)) • mixedEmbedding F (b k)) =
      ∑ j, trA F (ξ (e.symm j).1 * b (e.symm j).2) * t j := by sorry
