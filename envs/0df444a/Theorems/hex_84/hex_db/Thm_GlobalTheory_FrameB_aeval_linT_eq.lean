-- Prove2me | Theorems.hex_84.hex_db.Thm_GlobalTheory_FrameB_aeval_linT_eq
-- name    : GlobalTheory.FrameB.aeval_linT_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:00.772283+00:00
-- url     : https://prove2.me/theorems/84dbd746-b2be-5cad-8502-3cdb547e57a8
-- title:
--   Frame B: aeval lin T eq
-- statement:
--   The Frame B construction uses the aeval lin T eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L341-L362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EquivFrameBTheta.lean#L341-L362

import Mathlib
import Definitions.hex_47.hex_d8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_SuccMulSuccSubOneDivSucc
import Definitions.hex_f6.hex_93.Def_Formalism_LocalToGlobal_InertKernelTheory_SubBSplit
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Finset
noncomputable section
open GlobalTheory GlobalTheory.FrameB
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {Kc : Type} [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}

theorem GlobalTheory.FrameB.aeval_linT_eq (U : ∀ v : X.Pl, Fin (X.G.P.n' v) → Matrix (Fin (NN X.G.P.m X.t (j + 1))) (Fin (NN X.G.P.m X.t (j + 1))) Kc)
    (V : X.ZA j → X.ZA j → Kc)
    (hV : ∀ (v : X.Pl) (s : Fin (X.G.P.n' v)) (a a' : Fin (NN X.G.P.m X.t j)) (b b' : Fin (NN X.G.P.m X.t (j + 1))),
      V ⟨v, (s, a, b)⟩ ⟨v, (s, a', b')⟩ = if a = a' then U v s b b' else 0)
    (hV0 : ∀ x y : X.ZA j, (⟨y.1, y.2.1⟩ : Σ v : X.Pl, Fin (X.G.P.n' v)) ≠ ⟨x.1, x.2.1⟩ → V x y = 0) :
    MvPolynomial.aeval (linT fun x y => algebraMap Kc (XspC (X.Pj (j + 1)) Kc) (V x y)) = thU X Kc j U := by sorry
