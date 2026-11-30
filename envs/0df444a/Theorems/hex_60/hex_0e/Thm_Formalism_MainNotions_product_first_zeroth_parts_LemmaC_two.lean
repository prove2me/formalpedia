-- Prove2me | Theorems.hex_60.hex_0e.Thm_Formalism_MainNotions_product_first_zeroth_parts_LemmaC_two
-- name    : Formalism.MainNotions.product_first_zeroth_parts.LemmaC_two
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:08:27.143376+00:00
-- url     : https://prove2.me/theorems/600eb771-8c9a-5c9a-b9ba-93ebd5bfe690
-- title:
--   product first zeroth parts: Lemma C two
-- statement:
--   The product first zeroth parts construction uses the Lemma C two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1483-L1504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1483-L1504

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
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.LemmaC_two (hR : Rat0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w) (v) (b : ℤ) (hb : 0 ≤ b)
    (hSB : tL D u w b ((D.fm u).S 0 w) ≤ (D.fm u).Bw 0 w v)
    (hUB : Into D u w (Uop D u 0 v) ((D.fm u).Bw 0 w v) ((D.fm u).S 0 w))
    (hDS : Into D u w (Dop D u 0 v) ((D.fm u).S 0 w) ((D.fm u).Bw 0 w v))
    (ram : ∀ φ ∈ MramI D u 0, Uop D u 0 v φ ∈ MramI D u 0 ∧ Dop D u 0 v φ ∈ MramI D u 0 ∧
      Uop D u 0 v (Dop D u 0 v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N 0 - 1) • φ) :
    len D u w (Sram D u w) (imgL D u w ((((D.mem u).A.T : ℂ) ^ b) • Uop D u 0 v) (Sram D u w)) ≤
      len D u w ((D.fm u).Bw 0 w v) (tL D u w b ((D.fm u).S 0 w)) +
        ((D.what₂.places.ramIdx w * ((D.R.k - 1) * D.duS u) : ℕ) : ℕ∞) +
        len D u w (imgL D u w ((((D.mem u).A.T : ℂ) ^ b) • Uop D u 0 v) (Sram D u w)) (Sram D u w) := by sorry
