-- Prove2me | Theorems.hex_91.hex_53.Thm_Formalism_L2_DIV_du_local
-- name    : Formalism.L2.DIV.du_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T10:54:18.802026+00:00
-- url     : https://prove2.me/theorems/9153661c-c318-562a-8e22-204d5e22a242
-- title:
--   DIV: du local
-- statement:
--   The DIV construction uses the du local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L113-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/TauLatticeLatticeHolds.lean#L113-L166

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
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
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem Formalism.L2.DIV.du_local (w : HeightOneSpectrum (𝓞 K)) (M : Submodule (𝓞 K) (Fin n → K)) (hfg : M.FG)
    (B : GL (Fin n) K) (hB : IsBasisAt w M B) :
    ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • (1 : Matrix (Fin n) (Fin n) K) ∈ latticeTensorDualSpan M := by sorry
