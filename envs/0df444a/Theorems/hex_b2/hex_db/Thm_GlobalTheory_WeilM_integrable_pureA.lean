-- Prove2me | Theorems.hex_b2.hex_db.Thm_GlobalTheory_WeilM_integrable_pureA
-- name    : GlobalTheory.WeilM.integrable_pureA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:15:19.303895+00:00
-- url     : https://prove2.me/theorems/b2dbd0ca-33a5-546f-9f83-11939d9ba401
-- title:
--   Weil M: integrable pure A
-- statement:
--   The Weil M construction uses the integrable pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatIntegrable.lean#L17-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatIntegrable.lean#L17-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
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
open GlobalTheory GlobalTheory.WeilM
open scoped Classical

theorem GlobalTheory.WeilM.integrable_pureA {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (μ : @Measure (κ → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    (f : SInf F κ) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    @Integrable _ _ _ _ (borel _) (pureA F f g) μ := by sorry
