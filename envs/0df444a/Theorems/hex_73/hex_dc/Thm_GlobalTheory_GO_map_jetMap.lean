-- Prove2me | Theorems.hex_73.hex_dc.Thm_GlobalTheory_GO_map_jetMap
-- name    : GlobalTheory.GO.map_jetMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:53:29.578058+00:00
-- url     : https://prove2.me/theorems/73dcac43-0d9d-51ef-94ac-614f38b14642
-- title:
--   GO: map jet Map
-- statement:
--   The GO construction uses the map jet Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L64-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/TrueWtAddSSNonneg.lean#L64-L77

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open MvPolynomial Formalism.L2.Ker
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.GO.map_jetMap {L : Type} [Field L] (s : K →+* L) (J : (DVar ι a b →₀ ℕ) → K) (J' : (DVar ι a b →₀ ℕ) → L) (r : L) (n : ι → ℕ)
    (P : Formalism.L2.DIV.Pol K ι a)
    (h : ∀ μ ∈ (subD K ι a b (P * ∏ τ, frDet K a τ ^ n τ)).support,
      s (J (μ.comapDomain Sum.inr Sum.inr_injective.injOn)) = r * J' (μ.comapDomain Sum.inr Sum.inr_injective.injOn)) :
    MvPolynomial.map s (jetMap J n P) = r • jetMap J' 0 (MvPolynomial.map s (P * ∏ τ, frDet K a τ ^ n τ)) := by sorry
