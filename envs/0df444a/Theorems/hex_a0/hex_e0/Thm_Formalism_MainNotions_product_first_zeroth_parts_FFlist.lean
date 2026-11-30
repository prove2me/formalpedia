-- Prove2me | Theorems.hex_a0.hex_e0.Thm_Formalism_MainNotions_product_first_zeroth_parts_FFlist
-- name    : Formalism.MainNotions.product_first_zeroth_parts.FFlist
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:05.998444+00:00
-- url     : https://prove2.me/theorems/a0e04e0a-0c32-5f8c-af84-12d11c5b3a35
-- title:
--   product first zeroth parts: FFlist
-- statement:
--   The product first zeroth parts construction uses the FFlist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L568-L582
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L568-L582

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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
variable (hF : FiSt D u) (hM : DiaMul D u) (hX : CrossDia D u) (hU : UnfAll D u)
include hF hM hX hU

theorem Formalism.MainNotions.product_first_zeroth_parts.FFlist {i : ℕ} (hi : i ≤ D.R.m) (l : List (D.mem u).A.vT) :
    ∀ φ ∈ MramI D u i, ∀ ψ ∈ MramI D u i,
      (l.foldr (fun v g => (FFop D u i v).comp g) LinearMap.id) φ ∈ MramI D u i ∧
      (D.fm u).ipC i ((l.foldr (fun v g => (FFop D u i v).comp g) LinearMap.id) φ)
          ((l.foldr (fun v g => (FFop D u i v).comp g) LinearMap.id) ψ) =
        (((D.mem u).A.T : ℂ) ^ D.R.N i) ^ l.length * (D.fm u).ipC i φ ψ := by sorry
