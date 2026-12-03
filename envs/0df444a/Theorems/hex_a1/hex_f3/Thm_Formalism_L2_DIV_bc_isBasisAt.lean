-- Prove2me | Theorems.hex_a1.hex_f3.Thm_Formalism_L2_DIV_bc_isBasisAt
-- name    : Formalism.L2.DIV.bc_isBasisAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:00:30.478641+00:00
-- url     : https://prove2.me/theorems/a1f301e4-9932-4b63-a6ed-b8116ad3613e
-- title:
--   DIV: bc is Basis At
-- statement:
--   The DIV construction uses the bc is Basis At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L365-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L365-L369

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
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
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K')

theorem Formalism.L2.DIV.bc_isBasisAt {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {M : Submodule (𝓞 K) (Fin n → K)} {B : GL (Fin n) K}
    (h : IsBasisAt (bcBelow j w') M B) : IsBasisAt w' (bcLat j M) (Formalism.UG.bc j B) := by sorry
