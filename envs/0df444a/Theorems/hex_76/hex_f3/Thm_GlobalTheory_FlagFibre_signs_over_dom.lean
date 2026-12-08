-- Prove2me | Theorems.hex_76.hex_f3.Thm_GlobalTheory_FlagFibre_signs_over_dom
-- name    : GlobalTheory.FlagFibre.signs_over_dom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:34:45.359082+00:00
-- url     : https://prove2.me/theorems/76f3d091-28e5-526e-8985-b3008f6b71e8
-- title:
--   Flag Fibre: signs over dom
-- statement:
--   The Flag Fibre construction uses the signs over dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeadingMinorSignsOverBoundedFlagDomain.lean#L50-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeadingMinorSignsOverBoundedFlagDomain.lean#L50-L80

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecomposition
import Definitions.hex_66.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorSignsOverBoundedFlagDomain
import Theorems.hex_9b.hex_de.Thm_GlobalTheory_AddCoeff_reindex
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_32.hex_db.Thm_GlobalTheory_IsSymplecticBasis_reindex
import Theorems.hex_f8.hex_c7.Thm_GlobalTheory_Segre_Embeds_reindex
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_99.hex_ca.Thm_ReciprocityTheory_L2DbarEstimates_F_FlatWeightedEstimates_reindex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
open GlobalTheory GlobalTheory.FlagFibre

theorem GlobalTheory.FlagFibre.signs_over_dom : ∀ (r p q : ℕ) (e : Fin r ≃ Fin p ⊕ Fin q), IsBlockSL2Embedding e → ∀ (A : Matrix (Fin r) (Fin r) ℂ),
    reindex e e A = -Jpq p q → ∀ y : Low r → ℂ, toMat (base e y) ∈ hcDom p q →
    ∀ i : Fin (r + 1), 0 < psgn q i * (lminor ((uni y)ᴴ * A * uni y) i).re := by sorry
