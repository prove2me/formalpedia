-- Prove2me | Theorems.hex_61.hex_f1.Thm_Formalism_L2_DIV_actP_invTrK_vecP_and_actP_vecP
-- name    : Formalism.L2.DIV.actP_invTrK_vecP_and_actP_vecP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:30:25.987226+00:00
-- url     : https://prove2.me/theorems/61f16ef0-6db2-5e5a-91d4-7550ed0918dd
-- title:
--   DIV: act P inv Tr K vec P and act P vec P
-- statement:
--   The DIV construction uses the act P inv Tr K vec P and act P vec P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L291-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefModB.lean#L291-L294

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

theorem Formalism.L2.DIV.actP_invTrK_vecP_and_actP_vecP {K : Type} [Field K] (g : Unit → GL (Fin 2) K) (φ v : Fin 2 → K) :
    actP (fun _ => lamVec) (invTrK g) (vecP φ) =
        vecP ((((g ())⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)ᵀ *ᵥ φ) ∧
      actP (fun _ => lamVec) g (vecP v) = vecP ((g () : Matrix (Fin 2) (Fin 2) K) *ᵥ v) := by sorry
