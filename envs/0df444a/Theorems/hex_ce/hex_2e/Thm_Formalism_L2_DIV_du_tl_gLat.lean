-- Prove2me | Theorems.hex_ce.hex_2e.Thm_Formalism_L2_DIV_du_tl_gLat
-- name    : Formalism.L2.DIV.du_tl_gLat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:29.67725+00:00
-- url     : https://prove2.me/theorems/ce2e2ee4-226e-44cc-825c-bf59f7924667
-- title:
--   DIV: du tl g Lat
-- statement:
--   The DIV construction uses the du tl g Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L420-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L420-L422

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
variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_tl_gLat {ι : Type} (emb : ι → E →+* K) (τ : ι) (γ : GL (Fin n) E) (L : Submodule (𝓞 E) (Fin n → E)) :
    du_tl (emb τ) (gLat γ L) = gLat (embGL emb γ τ) (du_tl (emb τ) L) := by sorry
