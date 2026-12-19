-- Prove2me | Theorems.hex_78.hex_bf.Thm_QW02_all_sizes
-- name    : QW02.all_sizes
-- status  : Proved
-- author  : @mprotti
-- created : 2026-12-19T15:46:20.152746+00:00
-- url     : https://prove2.me/theorems/78bfb4f1-1fad-5f53-a0dd-d031bc8e18c2
-- title:
--   Exact transmission holds precisely for the proper subfamilies
-- statement:
--   For every prime $p$ and integer $n\ge4$, take $L=n-2$ and form the specified path channels. There are exactly $n$ histories $H$, with input dimension $p^{n+1}$, receiver dimension $p^2$, and logical dimension $p$. Each channel is trace preserving. For every $S\subseteq H$, one finite trace-preserving Kraus encoder with separate trace-preserving joint decoders for every $h\in S$ recovers all logical matrices exactly if and only if $S\ne H$. This includes the empty set. The encoder may depend on $S$.
-- source:
--   Common quantum encoders for n histories. Private AI-assisted research note prepared for Matthew Protti, 17 December 2026, Theorem 2, pages 3–5.

import Definitions.hex_ab.hex_0d.Def_QW02_coverable

namespace QW02
open PathBranches PathJoint
open scoped Matrix

theorem all_sizes (p n : ℕ) [Fact p.Prime] (hn : 4 ≤ n) :
    Fintype.card (History (n-2)) = n ∧
    Fintype.card (Input (n-2) p) = p ^ (n+1) ∧
    Fintype.card (Receiver p) = p ^ 2 ∧
    Fintype.card (Site p) = p ∧
    (∀ h : History (n-2), TP (channel (p := p) h)) ∧
    (∀ S : Set (History (n-2)), coverable p S ↔ S ≠ Set.univ) := by sorry

end QW02
