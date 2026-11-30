-- Prove2me | Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
-- name    : Light.Meets.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T07:33:11.715321+00:00
-- url     : https://prove2.me/theorems/7f257749-af52-43c9-8a83-6978cac68c30
-- title:
--   Meets: mono
-- statement:
--   More time and a weaker conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Calls.lean#L56-L59
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Calls.lean#L56-L59

module
public import Definitions.hex_fb.hex_8c.Def_Submission_ThreeSumApsp_Lang_Frames
public import Definitions.hex_80.hex_a6.Def_Submission_ThreeSumApsp_Lang_Calls
public import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono

set_option autoImplicit false
public section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
variable {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {T T' : ℕ} {R R' : ℤ → (ℕ → ℤ) → Prop}

theorem Light.Meets.mono (h : Meets lim P p d vals μ T R) (hT : T ≤ T') (hR : ∀ r μ', R r μ' → R' r μ') :
    Meets lim P p d vals μ T' R' := by sorry
