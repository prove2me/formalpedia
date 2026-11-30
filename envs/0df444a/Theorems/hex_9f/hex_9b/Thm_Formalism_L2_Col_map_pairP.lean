-- Prove2me | Theorems.hex_9f.hex_9b.Thm_Formalism_L2_Col_map_pairP
-- name    : Formalism.L2.Col.map_pairP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:57:46.843823+00:00
-- url     : https://prove2.me/theorems/9f9b66e9-3616-43dc-af51-2c9999df1a34
-- title:
--   Col: map pair P
-- statement:
--   The Col construction uses the map pair P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L145-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L145-L161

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
variable {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.map_pairP (s : K →+* ℂ) (lam : ι → DomWeight n) (Gd : ι → Matrix (Fin n) (Fin n) K)
    (B : ι → Matrix (Fin n) (Fin n) ℂ) (hB : ∀ τ, ((Gd τ).map s)ᵀ = B τ * (B τ)ᴴ)
    (F F' : MvPolynomial (ι × Fin n × Fin n) K) (hF : ∀ m, s (star (F.coeff m)) = star (s (F.coeff m))) :
    s (pairP lam Gd F F') = (∏ τ, ((Gd τ).map s).det ^ (lam τ).detShift) *
      nfAll lam (blockAct ℂ B (MvPolynomial.map s F')) (blockAct ℂ B (MvPolynomial.map s F)) := by sorry
