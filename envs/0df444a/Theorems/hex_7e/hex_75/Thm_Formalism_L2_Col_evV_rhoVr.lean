-- Prove2me | Theorems.hex_7e.hex_75.Thm_Formalism_L2_Col_evV_rhoVr
-- name    : Formalism.L2.Col.evV_rhoVr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:11:20.797037+00:00
-- url     : https://prove2.me/theorems/7e7538e8-0bb0-5d05-9a4d-fe9c869bd7f9
-- title:
--   Col: ev V rho Vr
-- statement:
--   The Col construction uses the ev V rho Vr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L248-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L248-L261

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.evV_rhoVr (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (γ : GL (Fin n) E) (F : VV K lam) :
    evV emb J lam s (rhoVr emb lam γ F) =
      fnOf _ (shiftOf lam) (atInf (embAt s emb) ((γ⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E)) (MvPolynomial.map s F.1) := by sorry
