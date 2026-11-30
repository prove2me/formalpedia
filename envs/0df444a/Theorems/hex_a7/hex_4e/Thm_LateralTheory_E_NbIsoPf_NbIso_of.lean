-- Prove2me | Theorems.hex_a7.hex_4e.Thm_LateralTheory_E_NbIsoPf_NbIso_of
-- name    : LateralTheory.E.NbIsoPf.NbIso_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:04:53.894396+00:00
-- url     : https://prove2.me/theorems/a74e98a9-2f8b-588c-8be5-d48ceff8aa0c
-- title:
--   Nb Iso Pf: Nb Iso of
-- statement:
--   The Nb Iso Pf construction uses the Nb Iso of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NbIsoPf.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/NbIsoPf.lean#L23-L27

import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf
import Definitions.hex_c2.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_NbIsoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut
open LateralTheory LateralTheory.E LateralTheory.E.NbIsoPf

theorem LateralTheory.E.NbIsoPf.NbIso_of (hS : SysFM) (hL : FlatMonoLim) : LateralTheory.E.SysPf.NbIso := by sorry
