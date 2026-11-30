-- Prove2me | Theorems.hex_d9.hex_7b.Thm_Formalism_L2_Col_map_fockS
-- name    : Formalism.L2.Col.map_fockS
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:00:17.659365+00:00
-- url     : https://prove2.me/theorems/d97b841c-d7e8-4ad7-8d5f-c28e0b23d533
-- title:
--   Col: map fock S
-- statement:
--   The Col construction uses the map fock S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L26-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/PolyFnLemmas.lean#L26-L39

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
variable {K : Type} [Field K] [StarRing K] {σ : Type}

theorem Formalism.L2.Col.map_fockS (s : K →+* ℂ) (f g : MvPolynomial σ K) (hf : ∀ m, s (star (f.coeff m)) = star (s (f.coeff m))) :
    s (fockS f g) = fockF (MvPolynomial.map s g) (MvPolynomial.map s f) := by sorry
