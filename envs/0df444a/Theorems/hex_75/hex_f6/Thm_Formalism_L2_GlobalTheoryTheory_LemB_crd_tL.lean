-- Prove2me | Theorems.hex_75.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_LemB_crd_tL
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.crd_tL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:01:34.737631+00:00
-- url     : https://prove2.me/theorems/75f61fa0-4e3d-5b83-8565-ee4b362060b1
-- title:
--   Lem B: crd t L
-- statement:
--   The Lem B construction uses the crd t L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/CrdLBwLe.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/CrdLBwLe.lean#L65-L78

import Definitions.hex_7d.hex_f3.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IsCrdExists
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_31.hex_be.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_CrdLBwLe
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LemB.crd_tL (T : Forms0 D u) (w : D.what₂.places.Pl) (hw : OverT D u w)
    (B : (D.mem u).C.cls 0 → GL (Fin (D.R.N 0)) D.host.E)
    (hB : ∀ c, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) (B c)) (b : ℤ)
    (y : ((D.fm u).lat 0).V) (hy : y ∈ tL D u w b ((D.fm u).S 0 w)) (c : (D.mem u).C.cls 0) :
    crd T B y c ∈ (intSubm D w ((D.fm u).lam 0)).map (scO (bwA_Ow D w) _ (((D.mem u).A.T : ℂ) ^ b)) := by sorry
