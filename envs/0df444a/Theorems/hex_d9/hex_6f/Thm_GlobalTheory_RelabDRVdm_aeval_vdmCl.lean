-- Prove2me | Theorems.hex_d9.hex_6f.Thm_GlobalTheory_RelabDRVdm_aeval_vdmCl
-- name    : GlobalTheory.RelabDRVdm.aeval_vdmCl
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T22:39:17.811409+00:00
-- url     : https://prove2.me/theorems/d96f8045-cd8c-5295-bd13-4e12bfa9b607
-- title:
--   Relab DRVdm: aeval vdm Cl
-- statement:
--   The Relab DRVdm construction uses the aeval vdm Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L139-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSubstitutionVandermondeClass.lean#L139-L171

import Mathlib
import Definitions.hex_66.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSub
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_55.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundlePullbackMetricFlagsCompat
import Definitions.hex_68.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSubstitutionVandermondeClass
import Theorems.hex_87.hex_dd.Thm_GlobalTheory_FlagFibre_IsBlockSL2Embedding_card
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelabDRVdm
open Classical
variable {D : D7} (O : Setup D)

theorem GlobalTheory.RelabDRVdm.aeval_vdmCl :
    aeval (GlobalTheory.RelabDR.rootSub O) (GlobalTheory.CovTestDR.vdmCl D.what₂.Tau O.N O.j) =
      C (((O.j.factorial : ℝ)⁻¹ * ((O.N - O.j).factorial : ℝ)⁻¹) ^ Fintype.card D.what₂.Tau) *
        ∏ τ : D.what₂.Tau, ((∏ a : Fin O.N, ∏ b : Fin O.N, gF O τ a b) * ∏ a : Fin O.N, ∏ b : Fin O.N, hF O τ a b) := by sorry
