-- Prove2me | Theorems.hex_6e.hex_12.Thm_Formalism_L2_DIV_bc_local_descent
-- name    : Formalism.L2.DIV.bc_local_descent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:41:58.59515+00:00
-- url     : https://prove2.me/theorems/6e12985f-233e-538a-bf38-5369bbea8a86
-- title:
--   DIV: bc local descent
-- statement:
--   The DIV construction uses the bc local descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L562-L609
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L562-L609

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

theorem Formalism.L2.DIV.bc_local_descent {σ : Type} {T : Submodule (𝓞 K) (MvPolynomial σ K)} (hfg : T.FG)
    (w' : HeightOneSpectrum (𝓞 K')) (P : MvPolynomial σ K)
    (h : MvPolynomial.map j P ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcPol j T)) :
    P ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal T := by sorry
