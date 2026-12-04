-- Prove2me | Theorems.hex_52.hex_6a.Thm_Formalism_L2_Ker_xs_elt
-- name    : Formalism.L2.Ker.xs_elt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:01:59.237781+00:00
-- url     : https://prove2.me/theorems/526a0ece-dfd0-5695-bc40-21349fd0e0d6
-- title:
--   Ker: xs elt
-- statement:
--   The Ker construction uses the xs elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/TwistComponentsCompatibleSystem.lean#L86-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/TwistComponentsCompatibleSystem.lean#L86-L112

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_7b.hex_e1.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_TwistComponentsCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.UG Formalism.UG.P Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.Ker.xs_elt (v : HeightOneSpectrum (𝓞 F)) (a : E)
    (h : ∀ P : HeightOneSpectrum (𝓞 E), P.asIdeal.under (𝓞 F) = v.asIdeal → P.valuation E a ≤ 1) :
    ∃ t : RInt F E, (t : AfE F E) = a ⊗ₜ[F] Formalism.L2.G.sgl F v 1 ∧
      ∀ P : HeightOneSpectrum (𝓞 E), P.valuation E a < 1 → t ∈ P.asIdeal.map (toRInt F E) := by sorry
