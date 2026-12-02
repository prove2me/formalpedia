-- Prove2me | Theorems.hex_7e.hex_6e.Thm_Formalism_L2_DIV_bc_map_mem_locP
-- name    : Formalism.L2.DIV.bc_map_mem_locP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:11:45.518064+00:00
-- url     : https://prove2.me/theorems/7e6e3540-3569-5da3-88a8-85d8efff9c60
-- title:
--   DIV: bc map mem loc P
-- statement:
--   The DIV construction uses the bc map mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L371-L376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L371-L376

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

theorem Formalism.L2.DIV.bc_map_mem_locP {σ : Type} (w' : HeightOneSpectrum (𝓞 K')) {T : Submodule (𝓞 K) (MvPolynomial σ K)}
    {F : MvPolynomial σ K} (h : F ∈ Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal T) :
    MvPolynomial.map j F ∈ Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcPol j T) := by sorry
