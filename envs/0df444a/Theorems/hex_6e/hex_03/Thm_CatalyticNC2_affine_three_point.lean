-- Prove2me | Theorems.hex_6e.hex_03.Thm_CatalyticNC2_affine_three_point
-- name    : CatalyticNC2.affine_three_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T07:58:24.042533+00:00
-- url     : https://prove2.me/theorems/6e036b18-8ff3-5d13-8cdb-bed4818953fd
-- title:
--   Affine functions over $\mathbb{F}_2$: $f(h)=f(0)+f(r)+f(r+h)$
-- statement:
--   This is the identity that lets an affine function of a hidden vector be evaluated with a single source call.
--
--   Let $V$ and $\beta$ be vector spaces over $\mathbb{F}_2$, let $L:V\to\beta$ be linear and $c\in\beta$, and put $f(v)=c+L(v)$. Then for all $r,h\in V$,
--
--   $$f(h)=f(0)+f(r)+f(r+h).$$
--
--   In the catalytic algorithm $r$ is the unknown content of a writable buffer and the source call turns it into $r+h$; the identity shows that evaluating $f$ before and after the call, together with $f(0)$, yields $f(h)$ whatever $r$ was.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 7, Section 4, paragraph "Evaluating an affine function in one source call"

import Mathlib

namespace CatalyticNC2

theorem affine_three_point {V β : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup β] [Module (ZMod 2) β] (c : β) (L : V →ₗ[ZMod 2] β) (r h : V) :
    c + L h = (c + L 0) + (c + L r) + (c + L (r + h)) := by sorry

end CatalyticNC2
