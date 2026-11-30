-- Prove2me | Theorems.hex_d7.hex_37.Thm_Formalism_MainNotions_product_first_zeroth_parts_ten_monomial
-- name    : Formalism.MainNotions.product_first_zeroth_parts.ten_monomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:32:51.795638+00:00
-- url     : https://prove2.me/theorems/d737df69-70c3-4f62-9150-fe38a6609745
-- title:
--   product first zeroth parts: ten monomial
-- statement:
--   The product first zeroth parts construction uses the ten monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ProductFirstZerothParts.lean#L388-L393
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/ProductFirstZerothParts.lean#L388-L393

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
variable (D : D7) (u : D.what₂.Word)
variable {ι : Type} [Fintype ι]

theorem Formalism.MainNotions.product_first_zeroth_parts.ten_monomial {n : ℕ} (v : ι → ((Fin n × Fin n) →₀ ℕ)) :
    ten (fun τ => MvPolynomial.monomial (v τ) (1 : ℂ)) =
      MvPolynomial.monomial (∑ σ, (v σ).mapDomain (Prod.mk σ)) 1 := by sorry
