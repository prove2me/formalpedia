-- Prove2me | Theorems.hex_76.hex_91.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_linAct_comb
-- name    : Formalism.L2.FormalSeriesBounds.SelfAdjointTop.linAct_comb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:50.410739+00:00
-- url     : https://prove2.me/theorems/7691c25b-525c-51d0-a2ea-ae655f1ea1d0
-- title:
--   Self Adjoint Top: lin Act comb
-- statement:
--   The Self Adjoint Top construction uses the lin Act comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfCore.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RankMaximalSelfCore.lean#L60-L66

import Definitions.hex_6a.hex_60.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLinearCombination
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_32.hex_e9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelfCuts
import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism.L2.FormalSeriesBounds.SelfAdjointTop
open MaximalIdealCongruence
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.SelfAdjointTop.linAct_comb {dd : ℕ} {ι : Type} [Fintype ι] (φ : Pt C 1 dd) (w : ι → C) (e : ι → Fin dd → C) :
    linAct φ (fun i => ∑ c, w c * e c i) = fun i => ∑ c, w c * linAct φ (e c) i := by sorry
