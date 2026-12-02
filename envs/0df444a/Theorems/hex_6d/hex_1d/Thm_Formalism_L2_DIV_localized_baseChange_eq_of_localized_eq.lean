-- Prove2me | Theorems.hex_6d.hex_1d.Thm_Formalism_L2_DIV_localized_baseChange_eq_of_localized_eq
-- name    : Formalism.L2.DIV.localized_baseChange_eq_of_localized_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:12:20.329745+00:00
-- url     : https://prove2.me/theorems/6d1db898-ba46-5ff2-aba7-f661ca740e81
-- title:
--   DIV: localized base Change eq of localized eq
-- statement:
--   The DIV construction uses the localized base Change eq of localized eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L351-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CoefficientsModP/BaseCh.lean#L351-L358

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

theorem Formalism.L2.DIV.localized_baseChange_eq_of_localized_eq {n : ℕ} (w' : HeightOneSpectrum (𝓞 K')) {A A' : Submodule (𝓞 K) (Fin n → K)}
    (h : Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A = Formalism.HermitianLatticesTheory.localization₂ (bcBelow j w').asIdeal A') :
    Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A) = Formalism.HermitianLatticesTheory.localization₂ w'.asIdeal (bcLat j A') := by sorry
