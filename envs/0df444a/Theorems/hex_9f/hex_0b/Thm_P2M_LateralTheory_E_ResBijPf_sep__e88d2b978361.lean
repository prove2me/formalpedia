-- Prove2me | Theorems.hex_9f.hex_0b.Thm_P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361
-- name    : P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:53.176475+00:00
-- url     : https://prove2.me/theorems/9f0b4a24-2bad-5ada-b8f1-5bf1710a6867
-- title:
--   P2 M Lateral Theory E Res Bij Pf sep  e88d2b978361: P2 M Lateral Theory E Res Bij Pf sep  e88d2b978361
-- statement:
--   The P2 M Lateral Theory E Res Bij Pf sep  e88d2b978361 construction uses the P2 M Lateral Theory E Res Bij Pf sep  e88d2b978361 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ResBijPf.lean#L19-L23

import Definitions.hex_53.hex_44.Def_Development_EtaleCohomology_EtaleSheaves_HZeroPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_97.hex_f8.Def_Development_EtaleCohomology_EtaleSheaves_ResBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ResBijPf

theorem P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361 {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U)
    (y z : Sec F U) (h : ∀ (V : Scheme.{0}) (g : V ⟶ U), S.arrows g → Sec.res g y = Sec.res g z) : y = z := by sorry

alias «LateralTheory».«E».«ResBijPf».«sep'» := P2M_LateralTheory_E_ResBijPf_sep__e88d2b978361
