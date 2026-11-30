-- Prove2me | Theorems.hex_96.hex_16.Thm_P2M_Formalism_L2_DIV_usage___3b7b58dbe0d2
-- name    : P2M_Formalism_L2_DIV_usage___3b7b58dbe0d2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:23.750154+00:00
-- url     : https://prove2.me/theorems/96165ff2-d45b-55cd-aa2d-1e621bf17a50
-- title:
--   P2 M Formalism L2 DIV usage   3b7b58dbe0d2: P2 M Formalism L2 DIV usage   3b7b58dbe0d2
-- statement:
--   The P2 M Formalism L2 DIV usage   3b7b58dbe0d2 construction uses the P2 M Formalism L2 DIV usage   3b7b58dbe0d2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L683-L684
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L683-L684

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
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}

theorem P2M_Formalism_L2_DIV_usage___3b7b58dbe0d2 (lam : ι → DomWeight n) (M : ι → Submodule (𝓞 K) (Fin n → K)) : delP lam M ≤ nabP lam M := by sorry

alias «Formalism».«L2».«DIV».«usage₁₁» := P2M_Formalism_L2_DIV_usage___3b7b58dbe0d2
