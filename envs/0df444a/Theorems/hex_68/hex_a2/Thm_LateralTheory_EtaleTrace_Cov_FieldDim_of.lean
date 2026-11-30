-- Prove2me | Theorems.hex_68.hex_a2.Thm_LateralTheory_EtaleTrace_Cov_FieldDim_of
-- name    : LateralTheory.EtaleTrace.Cov.FieldDim_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:30:32.083558+00:00
-- url     : https://prove2.me/theorems/68a201fc-5c42-5604-88a4-e114f370b286
-- title:
--   Cov: Field Dim of
-- statement:
--   The Cov construction uses the Field Dim of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FieldDimPf.lean#L19-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/FieldDimPf.lean#L19-L51

import Definitions.hex_94.hex_e0.Def_Development_EtaleCohomology_EtaleTrace_LCoverCut
import Definitions.hex_0b.hex_da.Def_Development_EtaleCohomology_EtaleTrace_FieldDimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.FieldDim_of : FieldDim := by sorry
