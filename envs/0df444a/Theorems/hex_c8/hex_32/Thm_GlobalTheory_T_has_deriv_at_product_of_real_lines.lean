-- Prove2me | Theorems.hex_c8.hex_32.Thm_GlobalTheory_T_has_deriv_at_product_of_real_lines
-- name    : GlobalTheory.T.has_deriv_at_product_of_real_lines
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:01:39.42627+00:00
-- url     : https://prove2.me/theorems/c8322277-d392-5bd8-87e9-fe06ca5c4291
-- title:
--   T: has deriv at product of real lines
-- statement:
--   The T construction uses the has deriv at product of real lines property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProductOfRealLinesStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtProductOfRealLinesStatement.lean#L6-L10

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLines
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtProductOfRealLinesStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.has_deriv_at_product_of_real_lines : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (k : ℕ) (δ : Fin k → ℝ → GAd σ J), (∀ i, IsRealLine σ J (δ i)) →
    ∀ f : GAd σ J → ℂ, IsSm σ J f → ∀ g,
      HasDerivAt (fun t : ℝ => f (g * (List.ofFn fun i => δ i t).prod)) (∑ i, lineDer (δ i) f g) 0 := by sorry
