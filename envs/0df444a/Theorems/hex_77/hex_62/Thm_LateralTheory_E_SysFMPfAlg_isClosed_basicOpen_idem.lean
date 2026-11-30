-- Prove2me | Theorems.hex_77.hex_62.Thm_LateralTheory_E_SysFMPfAlg_isClosed_basicOpen_idem
-- name    : LateralTheory.E.SysFMPfAlg.isClosed_basicOpen_idem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:47.744943+00:00
-- url     : https://prove2.me/theorems/77620d6e-ca3e-5380-b155-760e810a94d6
-- title:
--   Sys FMPf Alg: is Closed basic Open idem
-- statement:
--   The Sys FMPf Alg construction uses the is Closed basic Open idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfAlg.lean#L62-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfAlg.lean#L62-L76

import Definitions.hex_9d.hex_7c.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPf
import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.SysFMPfAlg
open LateralTheory.E.BuildCut
open AlgebraicGeometry

theorem LateralTheory.E.SysFMPfAlg.isClosed_basicOpen_idem {X : Scheme.{0}} {s : Γ(X, ⊤)} (hs : IsIdempotentElem s) :
    IsClosed (X.basicOpen s : Set X) := by sorry
