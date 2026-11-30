-- Prove2me | Theorems.hex_5b.hex_ca.Thm_DirectedGlobalMincut_Sampling_arborescence_crosses
-- name    : DirectedGlobalMincut.Sampling.arborescence_crosses
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:52:13.682907+00:00
-- url     : https://prove2.me/theorems/5bca8429-9377-4d54-b9f2-5cc309fab929
-- title:
--   Every arborescence crosses each rooted cut at least once
-- statement:
--   Every arborescence crosses each rooted cut.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$ and let $S\subseteq V$ be a rooted cut, i.e. $S\neq\emptyset$ and $r\notin S$. Then $T$ contains at least one arc entering $S$:
--
--   $$|T\cap\delta^-(S)|\ge1 .$$
--
--   Hence an arborescence 1-respects $S$ exactly when it crosses $S$ at most once. This is why $\mathbb E|T\cap\delta^-(S)|<3/2$ forces $\Pr[|T\cap\delta^-(S)|=1]>1/2$ in the proof of Theorem 1.1.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2, paragraph 'Sufficient goal: 1-respecting arborescence', p. 2: 'Every arborescence crosses each rooted cut at least once.' https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem arborescence_crosses {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (S : Finset (Fin n)) (hS : IsRootedCut r S) :
    1 ≤ (T ∩ G.enteringArcs S).card := by sorry

end DirectedGlobalMincut.Sampling
