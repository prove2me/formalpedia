-- Prove2me | Theorems.hex_b5.hex_7a.Thm_P2M_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_comm__eaf103f11d58
-- name    : P2M_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_comm__eaf103f11d58
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:36.160806+00:00
-- url     : https://prove2.me/theorems/b57a10e3-9c3f-5ea5-8b24-2f3c8ea85a09
-- title:
--   P2 M Formalism L2 Formal Series Bounds Log Ex pderiv comm  eaf103f11d58: P2 M Formalism L2 Formal Series Bounds Log Ex pderiv comm  eaf103f11d58
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds Log Ex pderiv comm  eaf103f11d58 construction uses the P2 M Formalism L2 Formal Series Bounds Log Ex pderiv comm  eaf103f11d58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePLogSt.lean#L22-L33

import Definitions.hex_6a.hex_0a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogExSt
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_cf.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_PoincEx
import Definitions.hex_54.hex_15.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLogSt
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
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.LogEx
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries PartialDerivEval

theorem P2M_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_comm__eaf103f11d58 {σ K : Type} [CommRing K] (i j : σ) (f : MvPowerSeries σ K) :
    pderiv K i (pderiv K j f) = pderiv K j (pderiv K i f) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«LogEx».«pderiv_comm'» := P2M_Formalism_L2_FormalSeriesBounds_LogEx_pderiv_comm__eaf103f11d58
