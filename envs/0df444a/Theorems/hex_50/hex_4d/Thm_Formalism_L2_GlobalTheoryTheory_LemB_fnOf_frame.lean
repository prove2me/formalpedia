-- Prove2me | Theorems.hex_50.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_LemB_fnOf_frame
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.fnOf_frame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T01:05:33.589634+00:00
-- url     : https://prove2.me/theorems/504d1920-ff0a-5d7a-bd0f-7743abb5e865
-- title:
--   Lem B: fn Of frame
-- statement:
--   The Lem B construction uses the fn Of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/IntSpanLeRat.lean#L69-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/IntSpanLeRat.lean#L69-L92

import Definitions.hex_b5.hex_5f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchCoordinatesOfSurjectivity
import Definitions.hex_68.hex_7b.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_LocalGlobalOfBasisIndependence
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LemB.fnOf_frame (B : GL (Fin (D.R.N 0)) D.host.E)
    (Q : MvPolynomial (D.what₂.Tau × Fin (D.R.N 0) × Fin (D.R.N 0)) ℂ) (y) :
    fnOf (gramC (gramN D 0 (Nat.zero_le _)) (embT D)) (shiftOf (lamT u 0)) 1
        (MvPolynomial.C (∏ τ, (atInf (embT D) ((B⁻¹ : GL (Fin (D.R.N 0)) D.host.E) :
          Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) τ).det ^ shiftOf (lamT u 0) τ) *
          subP (fun τ => atInf (embT D) ((B⁻¹ : GL (Fin (D.R.N 0)) D.host.E) :
            Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) τ) Q) y =
      fnOf (gramC (gramN D 0 (Nat.zero_le _)) (embT D)) (shiftOf (lamT u 0))
        (atInf (embT D) (B⁻¹ : GL (Fin (D.R.N 0)) D.host.E).1) Q y := by sorry
