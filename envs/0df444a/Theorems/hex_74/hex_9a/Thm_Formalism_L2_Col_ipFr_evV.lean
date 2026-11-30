-- Prove2me | Theorems.hex_74.hex_9a.Thm_Formalism_L2_Col_ipFr_evV
-- name    : Formalism.L2.Col.ipFr_evV
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:46:44.724599+00:00
-- url     : https://prove2.me/theorems/749a109a-c425-5177-9aaf-f771dccf4085
-- title:
--   Col: ip Fr ev V
-- statement:
--   The Col construction uses the ip Fr ev V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L678-L694
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L678-L694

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
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.ipFr_evV (emb : ι → E →+* K) (J : Matrix (Fin n) (Fin n) E) (lam : ι → DomWeight n) (s : K →+* ℂ)
    (o : Frames (gramC J (embAt s emb))) (ho : ∀ τ, (o.1 τ)ᴴ * gramC J (embAt s emb) τ * o.1 τ = 1)
    (F F' : VV K lam) (hF : ∀ m, s (star (F.1.coeff m)) = star (s (F.1.coeff m))) :
    ipFr (gramC J (embAt s emb)) lam o (evV emb J lam s F) (evV emb J lam s F') = s (pairVr emb lam J F F') := by sorry
