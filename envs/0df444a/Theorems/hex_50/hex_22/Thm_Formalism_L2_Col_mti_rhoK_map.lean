-- Prove2me | Theorems.hex_50.hex_22.Thm_Formalism_L2_Col_mti_rhoK_map
-- name    : Formalism.L2.Col.mti_rhoK_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:06:55.53123+00:00
-- url     : https://prove2.me/theorems/5022289d-3e16-55f2-b66f-32a62867a2f9
-- title:
--   Col: mti rho K map
-- statement:
--   The Col construction uses the mti rho K map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L187-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L187-L189

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_rhoK_map (lam : ι → DomWeight n) (g : ι → GL (Fin n) K) (F : VV K lam) :
    mtiMapVV s lam (rhoK lam g F) = rhoK lam (fun τ => Matrix.GeneralLinearGroup.map s (g τ)) (mtiMapVV s lam F) := by sorry
