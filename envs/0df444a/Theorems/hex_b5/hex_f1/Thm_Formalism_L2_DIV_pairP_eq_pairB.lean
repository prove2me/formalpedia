-- Prove2me | Theorems.hex_b5.hex_f1.Thm_Formalism_L2_DIV_pairP_eq_pairB
-- name    : Formalism.L2.DIV.pairP_eq_pairB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:19:59.278399+00:00
-- url     : https://prove2.me/theorems/b5f1f6ce-0739-409b-8dc8-3fcb32ce16df
-- title:
--   DIV: pair P eq pair B
-- statement:
--   The DIV construction uses the pair P eq pair B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L324-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L324-L339

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.pairP_eq_pairB {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
    (G : ι → GL (Fin n) K) (F F' : Pol K ι n) :
    pairP lam (fun τ => ((G τ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)) F F' =
      pairB lam (MvPolynomial.map (starRingEnd K) F) (actP lam G F') := by sorry
