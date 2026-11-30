-- Prove2me | Theorems.hex_6f.hex_38.Thm_GlobalTheory_IntegralPointsCompact_continuous_aeval_family
-- name    : GlobalTheory.IntegralPointsCompact.continuous_aeval_family
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:11:33.13813+00:00
-- url     : https://prove2.me/theorems/6f386f9b-5e09-5a24-a1b7-041004b2a951
-- title:
--   Integral Points Compact: continuous aeval family
-- statement:
--   The Integral Points Compact construction uses the continuous aeval family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsCompactIntegralPointsFiniteAdelicAlgebraicGrou.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/IsCompactIntegralPointsFiniteAdelicAlgebraicGrou.lean#L10-L17

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_4b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsCompactIntegralPointsFiniteAdelicAlgebraicGrou
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.IntegralPointsCompact

theorem GlobalTheory.IntegralPointsCompact.continuous_aeval_family {F A X σ : Type} [CommRing F] [CommRing A] [Algebra F A]
    [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace X] (f : X → σ → A)
    (hf : ∀ s, Continuous fun x => f x s) (P : MvPolynomial σ F) :
    Continuous fun x => MvPolynomial.aeval (f x) P := by sorry
