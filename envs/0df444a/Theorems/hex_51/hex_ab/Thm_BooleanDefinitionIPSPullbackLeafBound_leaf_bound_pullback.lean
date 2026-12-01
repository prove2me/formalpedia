-- Prove2me | Theorems.hex_51.hex_ab.Thm_BooleanDefinitionIPSPullbackLeafBound_leaf_bound_pullback
-- name    : BooleanDefinitionIPSPullbackLeafBound.leaf_bound_pullback
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T14:02:07.62243+00:00
-- url     : https://prove2.me/theorems/51abb180-1b25-52a4-b6f5-abb60e23b561
-- title:
--   Formula-leaf bound for Boolean-definition IPS pullback
-- statement:
--   Open candidate. For an explicitly ordered Boolean definition DAG of g AND, OR, NOT and constant gates, unfold a referenced shared definition separately at each use and count original-variable and constant leaves. If every unfolded wire has at most L leaves, L ≥ 1, then a shared S-gate extended IPS certificate of joint semantic degree D has an exact formal pullback of size O(S+g) and joint semantic degree at most 2LD. The original constraints include all original-variable Boolean axioms; the extension uses all wire Boolean axioms and standard gate-local Tseitin clauses. An extra output assertion is preserved only if it is already among the original constraints. The pullback circuit is exactly the formal composition with local-placeholder corrections and preserves the two IPS identities; the size constant is uniform. This is not a general CNF upper bound or a claimed original result.
-- source:
--   P06:374, P06:373, P06:372; event P06:v2:20261130T001945Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Definitions.hex_ab.hex_36.Def_Def_BooleanDefinitionIPSPullbackLeafBound

theorem BooleanDefinitionIPSPullbackLeafBound.leaf_bound_pullback : BooleanDefinitionIPSPullbackLeafBound.FullClaim := by sorry
