-- Prove2me | Theorems.hex_b9.hex_d3.Thm_Formalism_MainNotions_product_first_zeroth_parts_exponent_e1_count_bound
-- name    : Formalism.MainNotions.product_first_zeroth_parts.exponent_e1_count_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:22.022241+00:00
-- url     : https://prove2.me/theorems/b9d3b8d0-89ac-5cab-a35a-f003b77d1e75
-- title:
--   product first zeroth parts: exponent e1 count bound
-- statement:
--   The product first zeroth parts construction uses the exponent e1 count bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1115-L1122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1115-L1122

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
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
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.exponent_e1_count_bound (C : ℝ) (w : D.what₂.places.Pl) :
    ∑ τ, (2 * (Wt D u τ : ℝ) + C * D.R.N D.R.m + if τ ∉ tops D then 2 * (Wt D u τ : ℝ) + D.R.t else 0) ≤
      4 * ∑ τ, (Wt D u τ : ℝ) + (C + 1) * D.R.f * D.R.N D.R.m := by sorry
