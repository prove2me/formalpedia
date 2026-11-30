-- Prove2me | Theorems.hex_7c.hex_2c.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_cmp_mul
-- name    : Formalism.L2.FormalSeriesBounds.MulLFrob.cmp_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:12:53.274832+00:00
-- url     : https://prove2.me/theorems/7c2c6bec-ed49-5c54-9999-4af4c9d0217a
-- title:
--   Mul LFrob: cmp mul
-- statement:
--   The Mul LFrob construction uses the cmp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L65-L70

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.MulLFrob
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.MulLFrob.cmp_mul {P : Pt C 1 dd} (hP : ∀ j, constantCoeff (P j) = 0) (A B : Matrix (Fin dd) (Fin dd) (PS C 1 dd)) :
    cmp P (A * B) = cmp P A * cmp P B := by sorry
