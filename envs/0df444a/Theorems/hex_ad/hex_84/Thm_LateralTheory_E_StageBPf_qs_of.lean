-- Prove2me | Theorems.hex_ad.hex_84.Thm_LateralTheory_E_StageBPf_qs_of
-- name    : LateralTheory.E.StageBPf.qs_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:46.046138+00:00
-- url     : https://prove2.me/theorems/ad84b5cf-42eb-5137-9dbb-9c48dcb27336
-- title:
--   Stage BPf: qs of
-- statement:
--   The Stage BPf construction uses the qs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L19-L20

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_36.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StageBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.StageBPf

theorem LateralTheory.E.StageBPf.qs_of {X Y : Scheme.{0}} (f : X ⟶ Y) (h : IsAffineHom f) (hY : QuasiSeparatedSpace Y) : QuasiSeparatedSpace X := by sorry
