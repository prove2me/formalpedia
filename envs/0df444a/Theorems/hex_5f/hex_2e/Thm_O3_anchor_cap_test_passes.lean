-- Prove2me | Theorems.hex_5f.hex_2e.Thm_O3_anchor_cap_test_passes
-- name    : O3.anchor_cap_test_passes
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:26:10.187851+00:00
-- url     : https://prove2.me/theorems/5f2ea131-da4f-55b9-9df8-4e691f45f44b
-- title:
--   O3: anchor cap test passes
-- statement:
--   At every dyadic scale dominating the true smoothness constant, the
--   observable anchor test passes.  This is derived from the exact `L/2` descent
--   lemma and the native norming identities, rather than supplied as a
--   certificate.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L46-L93
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage3Anchor.lean#L46-L93

import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
set_option autoImplicit true
open O3
open Stage3Anchor

theorem O3.anchor_cap_test_passes {d : ℕ} {p : ℝ}
    (P : AdmissibleInstance d p)
    (hGpos : 0 < lpNorm (conjugateExponent p) (P.grad P.x0))
    {epoch : ℕ} (hscale : P.L ≤ anchorScale P.M0 epoch) :
    let cfg := P.anchorConfig
    let D := anchorRadius cfg.G cfg.M₀ epoch
    let y := anchorProbePoint cfg.q cfg.x₀ cfg.g₀ cfg.G cfg.M₀ epoch
    P.oracle.value y ≤ cfg.f₀ - cfg.G * D / 2 := by sorry
