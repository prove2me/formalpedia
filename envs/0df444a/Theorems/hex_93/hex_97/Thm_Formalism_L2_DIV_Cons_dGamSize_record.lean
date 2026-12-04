-- Prove2me | Theorems.hex_93.hex_97.Thm_Formalism_L2_DIV_Cons_dGamSize_record
-- name    : Formalism.L2.DIV.Cons.dGamSize_record
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:49.044387+00:00
-- url     : https://prove2.me/theorems/9397b047-42c2-562d-a175-43f9c9c6efc1
-- title:
--   Cons: d Gam Size record
-- statement:
--   The Cons construction uses the d Gam Size record property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBDGam.lean#L174-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityConstruction/RBDGam.lean#L174-L207

import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Definitions.hex_81.hex_d1.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBDGam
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
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}

theorem Formalism.L2.DIV.Cons.dGamSize_record {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ} (A : FamIn D.what₂.LL G Pl0 T m)
    (P0 : Subgroup G) (ψ0 : P0 →* D.what₂.LLˣ) (hT : Finite T) (L : SizeData₂ D) (hSG : SizeG L) (hSC : SizeCond L)
    (Del h0 : ℕ) (Nc : ℝ) (hNc : 0 ≤ Nc) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (u0 : D.what₂.Word)
    (hGam : ∀ j t c, Fintype.card ((A.fam.L j t).S.Gam c) ∣ (D.mem u0).C.DGam)
    (C : ℝ) (hC : 0 ≤ C) (hF : FactDGam D C) (s : ℕ) (cs : ℝ)
    (hs : Real.log (s : ℝ) ≤ cs * (ofRecord D L Del h0).unitE Nc) :
    DGamSize A P0 ψ0 (ofRecord D L Del h0) Nc hT s (2 + 9 * C + cs) := by sorry
