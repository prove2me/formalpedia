-- Prove2me | Theorems.hex_64.hex_80.Thm_Formalism_L2_DIV_du_tauLat_eq
-- name    : Formalism.L2.DIV.du_tauLat_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:40:30.790334+00:00
-- url     : https://prove2.me/theorems/64808f12-26e2-45ed-850d-35041f7488a8
-- title:
--   DIV: du tau Lat eq
-- statement:
--   The DIV construction uses the du tau Lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L22-L23

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_tauLat_eq {ι : Type} (emb : ι → E →+* K) (τ : ι) (L : Submodule (𝓞 E) (Fin n → E)) :
    tauLat emb τ L = du_tl (emb τ) L := by sorry
