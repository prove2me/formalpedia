-- Prove2me | Theorems.hex_c8.hex_f5.Thm_P2M_LateralTheory_EtaleTrace_tz_isUnit___e9def04e4f5c
-- name    : P2M_LateralTheory_EtaleTrace_tz_isUnit___e9def04e4f5c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:43:46.636736+00:00
-- url     : https://prove2.me/theorems/c8f51660-601c-54e7-9ed5-faeb36bfdfea
-- title:
--   P2 M Lateral Theory Etale Trace tz is Unit   e9def04e4f5c: P2 M Lateral Theory Etale Trace tz is Unit   e9def04e4f5c
-- statement:
--   The P2 M Lateral Theory Etale Trace tz is Unit   e9def04e4f5c construction uses the P2 M Lateral Theory Etale Trace tz is Unit   e9def04e4f5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfSplit.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TwZeroPfSplit.lean#L8-L15

import Definitions.hex_ae.hex_da.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPf
import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.EtaleTrace

theorem P2M_LateralTheory_EtaleTrace_tz_isUnit___e9def04e4f5c (X : Scheme.{0}) (f : Γ(X, ⊤)) : IsUnit ((X.basicOpen f).ι.appTop.hom f) := by sorry

alias «LateralTheory».«EtaleTrace».«tz_isUnit_ι» := P2M_LateralTheory_EtaleTrace_tz_isUnit___e9def04e4f5c
