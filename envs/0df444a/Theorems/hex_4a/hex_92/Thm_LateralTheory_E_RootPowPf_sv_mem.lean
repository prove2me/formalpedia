-- Prove2me | Theorems.hex_4a.hex_92.Thm_LateralTheory_E_RootPowPf_sv_mem
-- name    : LateralTheory.E.RootPowPf.sv_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:32.94828+00:00
-- url     : https://prove2.me/theorems/4a923f6e-2c7b-5b04-8032-c929bd7af83a
-- title:
--   Root Pow Pf: sv mem
-- statement:
--   The Root Pow Pf construction uses the sv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L79-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RootPowPf.lean#L79-L85

import Definitions.hex_f9.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_UliftSmulEq
import Definitions.hex_eb.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_RootPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.RootPowPf

theorem LateralTheory.E.RootPowPf.sv_mem {q : ℕ} {Y : Scheme.{0}} (ζ ξ : Prim q Γ(Y, ⊤)) : sv ζ ξ ∈ Scheme.etaleTopology Y := by sorry
