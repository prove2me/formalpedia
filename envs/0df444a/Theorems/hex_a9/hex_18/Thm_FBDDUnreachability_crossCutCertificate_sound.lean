-- Prove2me | Theorems.hex_a9.hex_18.Thm_FBDDUnreachability_crossCutCertificate_sound
-- name    : FBDDUnreachability.crossCutCertificate_sound
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:00:23.875074+00:00
-- url     : https://prove2.me/theorems/a9186c7b-42d9-56c7-89be-9802c75b300e
-- title:
--   Soundness of a state-graph cross-cut unreachability certificate
-- statement:
--   Let $G=(V,E)$ be a directed graph with a topological cut: once a path reaches the after-cut side, it cannot return to the before-cut side. Let the root $r$ lie before the cut and the target $t$ after it. Let $F$ contain $r$ and be forward closed under edges that remain before the cut, and let $B$ contain $t$ and be backward closed under edges that remain after the cut. If no edge crosses from a vertex in $F$ before the cut to a vertex in $B$ after the cut, then there is no directed path from $r$ to $t$.
--
--   This is a soundness criterion for an unreachability certificate on the complete state graph. It does not assert that such a certificate is small or efficiently found; a compressed representation requires a separate boundary-compatibility argument.
-- source:
--   TradeCatLabs imported FBDD research progress, Git revision 0f99ff2d152809bffabf2e6ee787db73f78a15b7, source blob 720a73805f21aef0499c7c3c49f400ffcf16ffeb.

import Definitions.hex_2e.hex_ce.Def_T69FbddCrossCut

theorem FBDDUnreachability.crossCutCertificate_sound {V : Type} (edge : V → V → Prop) (after front back : V → Prop) (root target : V) (cert : FBDDUnreachability.CrossCutCertificate edge after front back root target) : ¬ FBDDUnreachability.Path edge root target := by sorry
