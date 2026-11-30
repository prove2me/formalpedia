-- Prove2me | Theorems.hex_d5.hex_c8.Thm_PvsNP_PortStreamReplay_visit_preserved_by_work_translation
-- name    : PvsNP.PortStreamReplay.visit_preserved_by_work_translation
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:52:22.841545+00:00
-- url     : https://prove2.me/theorems/d5c88cb3-86f9-41e0-bc83-0fab787367ec
-- title:
--   An integer work-tape translation preserves a port visit
-- statement:
--   A local multi-port work-tape visit remains a valid visit when its entire active region and work configuration are translated by the same integer displacement. All sequential read offsets and read events remain the same.
-- source:
--   Relative one-head replay for local window geometry and exact digest movement.

import Definitions.hex_c3.hex_7b.Def_MultiplePortTiledTrace

open PvsNP PvsNP.PortStreamReplay PvsNP.WorkBoundarySplice

theorem PvsNP.PortStreamReplay.visit_preserved_by_work_translation {Port Read Q Γ : Type}
    [DecidableEq Port] {M : Program Port Read Q Γ} {word : Word Port Read}
    {mask : ℤ → Bool} {owner : Bool} {a b : Cursor Port Q Γ}
    {reads : List (Port × ℕ)} (delta : ℤ)
    (run : Segment M word mask owner a b reads) :
    let shifted (c : Cursor Port Q Γ) : Cursor Port Q Γ :=
      ⟨⟨c.work.state, c.work.head + delta, fun j => c.work.tape (j - delta)⟩, c.next⟩
    Segment M word (fun j => mask (j - delta)) owner (shifted a) (shifted b) reads := by sorry
