-- Prove2me | Theorems.hex_bf.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MulLFrob_formalGroupLaw_ev_x_zero
-- name    : Formalism.L2.FormalSeriesBounds.MulLFrob.formalGroupLaw_ev_x_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:23.715112+00:00
-- url     : https://prove2.me/theorems/bf0d0c05-186c-5111-8570-d98c8936c23c
-- title:
--   Mul LFrob: formal Group Law ev x zero
-- statement:
--   The Mul LFrob construction uses the formal Group Law ev x zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/GermEvalOneStandardPointSelf.lean#L46-L54

import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Definitions.hex_34.hex_e7.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGmExLem
import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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

theorem Formalism.L2.FormalSeriesBounds.MulLFrob.formalGroupLaw_ev_x_zero (G : FGLaw C dd) (i : Fin dd) : ev (n := 1) ![pt C dd 0, 0] (G.F i) = X ((0 : Fin 1), i) := by sorry
