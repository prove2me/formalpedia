-- Prove2me | Theorems.hex_bf.hex_f5.Thm_P2M_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_D__88a7c3207901
-- name    : P2M_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_D__88a7c3207901
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:00.599997+00:00
-- url     : https://prove2.me/theorems/bff54af0-9b27-5f9a-a2dc-4815b8f05bc9
-- title:
--   P2 M Formalism Main Notions product first zeroth parts Unf Q D  88a7c3207901: P2 M Formalism Main Notions product first zeroth parts Unf Q D  88a7c3207901
-- statement:
--   The P2 M Formalism Main Notions product first zeroth parts Unf Q D  88a7c3207901 construction uses the P2 M Formalism Main Notions product first zeroth parts Unf Q D  88a7c3207901 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L335-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L335-L337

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
open Formalism.MainNotions.product_first_zeroth_parts.Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)
include H

theorem P2M_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_D__88a7c3207901 {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (Λ) {x} (hx : x ≠ 0) :
    H.Q Λ x (Dop D u i v φ) = ∑ f ∈ Finset.univ.filter (fun f => pair f x = 1), H.P Λ f φ := by sorry

alias «Formalism».«MainNotions».«product_first_zeroth_parts».«Unf».«Q_D'» := P2M_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_D__88a7c3207901
